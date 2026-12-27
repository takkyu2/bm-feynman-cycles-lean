module

public import Cycles.Ladder

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

variable {v : Vec (Fin n)}
local notation "P" => parity (Fin n)
local notation "X₀" => ex (0:Fin n)
local notation "S" => shift (1:Fin n)

variable {Q : Matrix (Fin n) (Fin n) ℝ} {levels : Fin n → ℝ} {E : ℝ}
local notation "D" => lowerOp (periodic n)
local notation "B" => block 1 (periodic n)

local notation "T" => fShift n
local notation "R" => fShift n * fShift n
local notation "W" => (fShift n * fShift n - 1)

theorem empty_line (hv : ∀ i, D i *ᵥ v = 0) : R *ᵥ v = v := by
  have unit (w : Vec (Fin n)) (hn : w ⬝ᵥ w = 1) (hw : ∀ i, D i *ᵥ w = 0) :
      R *ᵥ w = w := by
    obtain ⟨A,ha,ht,_,hq⟩ := project_vacuum (periodic_orthogonal n)
    have vac (z : Vec (Fin n)) (hz : ∀ i, D i *ᵥ z = 0) : z ⬝ᵥ z ≤ z ⬝ᵥ A *ᵥ z := by
      have h (i : Fin n) : z ⬝ᵥ z + z ⬝ᵥ modeSign (periodic n) i *ᵥ z = 0 := by
        have he := lower_self (periodic_orthogonal n) i z
        rw [hz,zero_dotProduct] at he
        linarith
      have hh := hq z
      simp only [h,sum_const_zero] at hh
      linarith
    have hc := vac w hw
    rw [hn] at hc
    have he := rank_one ha ht hn hc
    have hn' : (T *ᵥ w) ⬝ᵥ (T *ᵥ w) = 1 := (dot_orthogonal (f_orthogonal n) w w).trans hn
    have hh : ∀ i, D i *ᵥ (T *ᵥ w) = 0 := by
      intro i
      have hi := f_lower (i-1)
      rw [next,sub_add_cancel] at hi
      rw [mulVec_mulVec,← hi,← mulVec_mulVec,hw,mulVec_zero]
    have hq' := vac _ hh
    rw [he,outer_form,hn'] at hq'
    have hj := residual hn (T *ᵥ w)
    rw [hn'] at hj
    have hk : (w ⬝ᵥ (T *ᵥ w))^2 = 1 := by linarith only [hq',hj]
    have hu := overlap_one hn hn' hk
    rw [← mulVec_mulVec,hu,mulVec_smul]
    conv_lhs => arg 2;rw [hu]
    rw [smul_smul,← sq,hk,one_smul]
  by_cases hz : v = 0
  · rw [hz,mulVec_zero]
  have hp := sq_pos hz
  let a := (Real.sqrt (v ⬝ᵥ v))⁻¹
  have hn : (a • v) ⬝ᵥ (a • v) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    unfold a;rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hu := unit _ hn (by intro i;rw [mulVec_smul,hv,smul_zero])
  rw [mulVec_smul] at hu
  exact smul_right_injective _ (by unfold a;positivity : a ≠ 0) hu

theorem double_orthogonal (n : ℕ) [NeZero n] :
    (fShift n * fShift n)ᵀ * (fShift n * fShift n) = 1 := by
  rw [transpose_mul,← mul_assoc,mul_assoc (fShift n)ᵀ (fShift n)ᵀ (fShift n),f_orthogonal,mul_one,f_orthogonal]

theorem f_double (i : Fin n) : R * D i = D (next (next i)) * R := by
  rw [mul_assoc,f_lower,← mul_assoc,f_lower,mul_assoc]

theorem affine_zero (v : Vec (Fin n)) (hv : R *ᵥ (W *ᵥ v) = W *ᵥ v) :
    W *ᵥ v = 0 := by
  apply dotProduct_self_eq_zero.mp
  have h := dot_orthogonal (double_orthogonal n) (W *ᵥ v) v
  rw [hv] at h
  conv_lhs => arg 2;rw [sub_mulVec,one_mulVec]
  rw [dotProduct_sub,h,sub_self]

theorem null_energy (hv : fEnergy n *ᵥ v = (0:ℝ) • v) : W *ᵥ v = 0 := by
  obtain ⟨Q,l,hf⟩ := RForm.split (per_symm n)
  have hp := f_partition hf hv
  rw [mul_zero,zero_mul] at hp
  have he := (sum_eq_zero_iff_of_nonneg (fun a _ =>
     mul_nonneg (mode_pos hf a) (sq_nn (channel Q a *ᵥ v)))).mp hp
  have hg := (f_gradient hf v).symm.trans (sum_eq_zero fun a _ => by
    rw [sq,mul_assoc,he a (mem_univ _),mul_zero])
  have hi (i : Fin n) : D (next i) *ᵥ v = D i *ᵥ v := by
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      sq_nn ((D (next j) - D j) *ᵥ v))).mp hg i (mem_univ _)
    have hz := dotProduct_self_eq_zero.mp h
    rw [sub_mulVec] at hz;exact sub_eq_zero.mp hz
  have ha (j : ℕ) : D (↑j) *ᵥ v = D 0 *ᵥ v := by
    induction j with
    | zero => rw [Nat.cast_zero]
    | succ j ih => rw [Nat.cast_succ,← next,hi,ih]
  have hb (i : Fin n) : D i *ᵥ v = D 0 *ᵥ v := by simpa using ha i.val
  have hc (i : Fin n) : D i *ᵥ (D 0 *ᵥ v) = 0 := by
    rw [← hb i,mulVec_mulVec]
    have h := lower_lower (periodic_orthogonal n) i i
    rw [← two_smul ℝ] at h
    rw [(smul_eq_zero.mp h).resolve_left (by norm_num),Matrix.zero_mulVec]
  apply affine_zero
  apply empty_line
  intro i
  have h := f_double (i-1-1)
  simp only [next,sub_add_cancel] at h
  rw [sub_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec,← h,← mulVec_mulVec,hb,hb i,
    empty_line hc,sub_self]

end Cycles.Spin
