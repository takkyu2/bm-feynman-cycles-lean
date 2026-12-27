module

public import Cycles.Null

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

omit [NeZero n] in
theorem vec_add_sq (x y : Vec (Fin n)) :
    (x+y) ⬝ᵥ (x+y) ≤ 2*(x ⬝ᵥ x) + 2*(y ⬝ᵥ y) := by
  have h := sq_nn (x-y)
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub] at h ⊢
  linarith

theorem shift_cost (hf : Frame B Q levels) (v : Vec (Fin n)) :
    (∑ a, (channel Q a *ᵥ (W *ᵥ v) - W *ᵥ (channel Q a *ᵥ v)) ⬝ᵥ
            (channel Q a *ᵥ (W *ᵥ v) - W *ᵥ (channel Q a *ᵥ v))) ≤
      4 * ∑ a, (levels a)^2 * ((channel Q a *ᵥ v) ⬝ᵥ (channel Q a *ᵥ v)) := by
  let y (i : Fin n) := D i *ᵥ (W *ᵥ v) - W *ᵥ (D i *ᵥ v)
  have he (a : Fin n) : channel Q a *ᵥ (W *ᵥ v) - W *ᵥ (channel Q a *ᵥ v) = mix Q y a := by
    simp only [channel_vec,mix,y,smul_sub,sum_sub_distrib,mulVec_sum,mulVec_smul]
  simp only [he]
  rw [hf.vector_norm,f_gradient hf]
  let z (i : Fin n) := (D (next i) - D i) *ᵥ v
  have hh (i : Fin n) : y (next (next i)) = R *ᵥ (-(z i + z (next i))) := by
    unfold y z
    rw [sub_mulVec,one_mulVec,sub_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec,
      ← f_double,← mulVec_mulVec,sub_mulVec,sub_mulVec,mulVec_neg,mulVec_add,mulVec_sub,
      mulVec_sub]
    abel
  have hw : (∑ i, y i ⬝ᵥ y i) = ∑ i, y (next (next i)) ⬝ᵥ y (next (next i)) := by
    symm;exact sum_equiv (Equiv.addRight (1:Fin n) |>.trans (Equiv.addRight 1)) (by simp)
      fun i _ => rfl
  have hx : (∑ i, z (next i) ⬝ᵥ z (next i)) = ∑ i, z i ⬝ᵥ z i :=
    sum_equiv (Equiv.addRight 1) (by simp) (fun i _ => rfl)
  rw [hw]
  simp only [hh,dot_orthogonal (double_orthogonal n),neg_dotProduct,dotProduct_neg,neg_neg]
  refine le_trans (sum_le_sum fun i _ => vec_add_sq (z i) (z (next i))) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,hx]
  change 2*_+2*_ ≤ 4 * ∑ i, z i ⬝ᵥ z i
  linarith

theorem w_energy (hv : fEnergy n *ᵥ v = E • v) : fEnergy n *ᵥ (W *ᵥ v) = E • (W *ᵥ v) := by
  have h : fEnergy n * W = W * fEnergy n := by
    rw [mul_sub,sub_mul,mul_one,one_mul,← mul_assoc,← f_comm,mul_assoc,← f_comm,mul_assoc]
  rw [mulVec_mulVec,h,← mulVec_mulVec,hv,mulVec_smul]

end Cycles.Spin
