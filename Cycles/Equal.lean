module

public import Cycles.Endpoint

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

variable [NeZero n]

/-- Trigonometric Cauchy matrices with a half-integer offset. -/
def kernelZ (n : ℕ) (x : ℝ) := Real.sin (theta n x)
def entryZ (n : ℕ) (x : ℝ) := 1/((n:ℝ)*kernelZ n x)
def table (n k : ℕ) (a : ℤ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => entryZ n ((a:ℝ)+j.val-i.val)

def spatial (n k : ℕ) := (table n k 0).det
def temporal (n k : ℕ) := (table n k (-2)).det

theorem kernel_nonzero (a : ℤ) : kernelZ n a ≠ 0 := by
  intro h
  obtain ⟨l,hl⟩ := Real.sin_eq_zero_iff.mp h
  rw [theta,mesh] at hl
  have hp := Real.pi_pos
  have hn := count_pos n
  field_simp at hl
  have he : (2:ℝ)*((l:ℝ)*n) = 2*a+1 := by linarith only [hl]
  have hh : (2:ℤ)*(l*n) = 2*a+1 := by exact_mod_cast he
  omega

theorem wick_pair (hu : Ground n u) (f g : Fin k → Fin n) (P : Fin (k+1) → Mat (Fin n))
    (hf : Function.Injective f) (hp : ∀ i, P i * (P i)ᵀ = 1)
    (he : ∀ i : Fin k, majB (f i) * majA (g i) = (P i.castSucc)ᵀ * P i.succ) :
    (P 0 *ᵥ u) ⬝ᵥ (P (Fin.last k) *ᵥ u) = (-((anti n).submatrix f g)).det := by
  have hm := telescope f g P hf hp (fun i => mul_eq_one_comm.mp (hp i)) he
  have hs : (strand majB f *ᵥ u) ⬝ᵥ (strand majA g *ᵥ u) =
      (-1:ℝ)^k * ((P 0 *ᵥ u) ⬝ᵥ (P (Fin.last k) *ᵥ u)) := by
    have h₁ := move (strand majB f)ᵀ u (strand majA g *ᵥ u)
    rw [transpose_transpose,mulVec_mulVec,hm,smul_mulVec,dotProduct_smul,smul_eq_mul,
      ← mulVec_mulVec,move,transpose_transpose] at h₁
    exact h₁.symm
  rw [Matrix.det_neg,Fintype.card_fin,← wick (lower_kill hu) hu.2.1 f g hf,hs,
    ← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

def node (hk : k < n) (i : Fin (k+1)) : Fin n := ⟨i.val,by omega⟩

omit [NeZero n] in
theorem node_inj (hk : k < n) : Function.Injective (node hk) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)

omit [NeZero n] in
theorem shifted (h : k < n) (i j : Fin (k+1)) :
    -anti n (node h i) (node h j) = entryZ n ((j.val:ℝ)-i.val-1) := by
  simp only [anti,node,of_apply,cosec,entryZ,kernelZ,
    show (j.val:ℝ)-i.val-1 = -(i.val-(j.val:ℝ))-1 by ring,
    theta_neg,Real.sin_neg]
  simp only [div_eq_mul_inv,mul_inv,inv_neg];ring

theorem spatial_eq (hu : Ground n u) (hk : k < n) :
    (zed (node hk 0) *ᵥ u) ⬝ᵥ (zed (node hk (Fin.last k)) *ᵥ u) = spatial n k := by
  refine (wick_pair hu (node hk ∘ Fin.castSucc) (node hk ∘ Fin.succ) (zed ∘ node hk)
    ((node_inj hk).comp (Fin.castSucc_injective k)) (fun i => by simp)
    (fun i => by simp only [Function.comp_apply,zed_t];exact ba_next rfl)).trans ?_
  unfold spatial; congr 1;ext i j
  simp only [Matrix.neg_apply,submatrix_apply,Function.comp_apply,shifted,Fin.val_succ,Fin.val_castSucc,
    table,of_apply,Int.cast_zero,Nat.cast_add,Nat.cast_one]
  congr 1;ring

theorem temporal_eq (hu : Ground n u) (hk : k < n) :
    (skew (node hk 0) *ᵥ u) ⬝ᵥ (skew (node hk (Fin.last k)) *ᵥ u) = temporal n k := by
  refine (wick_pair hu (node hk ∘ Fin.succ) (node hk ∘ Fin.castSucc) (skew ∘ node hk)
    ((node_inj hk).comp (Fin.succ_injective k)) (fun _ => skew_norm _) (fun i => ba_prev rfl)).trans ?_
  unfold temporal; congr 1;ext i j
  simp only [Matrix.neg_apply,submatrix_apply,Function.comp_apply,shifted,Fin.val_succ,Fin.val_castSucc,
    table,of_apply,Int.cast_neg,Int.cast_ofNat,Nat.cast_add,Nat.cast_one]
  congr 1;ring

end Cycles.Spin
