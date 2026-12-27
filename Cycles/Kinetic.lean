module

public import Cycles.VectorFrame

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

def fEnergy (n : ℕ) [NeZero n] : Mat (Fin n) :=
  (block 1 (periodic n)).trace • (1:Mat (Fin n)) + free n 1

def channel (Q : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) : Mat (Fin n) :=
  ∑ i, Q i a • D i

omit [NeZero n] in
theorem channel_vec (Q : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) (v : Vec (Fin n)) :
    channel Q a *ᵥ v = mix Q (fun i => D i *ᵥ v) a := by
  simp only [channel,sum_mulVec,smul_mulVec,mix]

theorem f_symm (n : ℕ) [NeZero n] : (fEnergy n)ᵀ = fEnergy n := by
  have he := free_sum (periodic_orthogonal n) 1
  rw [fEnergy,he,transpose_add,transpose_smul,transpose_one]
  simp only [transpose_sum,transpose_smul,bond_t]

theorem f_comm (n : ℕ) [NeZero n] : fShift n * fEnergy n = fEnergy n * fShift n := by
  rw [fEnergy,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,f_free]

theorem mode_pos (hf : Frame B Q levels) (a : Fin n) : 0 ≤ levels a := by
  have h := diagonal_form (per_symm n) slope_sum_bound (fun i (_ : Unit) => Q i a)
  rw [zero_mul,by_component,Fintype.sum_unique] at h
  exact h.trans_eq (hf.energy a)

theorem f_pos (v : Vec (Fin n)) : 0 ≤ v ⬝ᵥ fEnergy n *ᵥ v := by
  have h := diagonal_form (per_symm n) slope_sum_bound (fun i => D i *ᵥ v)
  rw [zero_mul,square_form (periodic_orthogonal n) (per_symm n)] at h
  rw [fEnergy,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  linarith

theorem f_partition (hf : Frame B Q levels) (hv : fEnergy n *ᵥ v = E • v) :
    (∑ a, levels a * ((channel Q a *ᵥ v) ⬝ᵥ (channel Q a *ᵥ v))) = 2*E*(v ⬝ᵥ v) := by
  simp only [channel_vec]
  rw [hf.vector_form,square_form (periodic_orthogonal n) (per_symm n)]
  have h := congrArg (fun w => v ⬝ᵥ w) hv
  simp only [fEnergy,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul] at h
  rw [h,mul_assoc]

theorem block_diff (v : Fin n → ℝ) :
    B *ᵥ v = periodic n *ᵥ (fun i => v i - v (i-1)) := by
  have hp (i : Fin n) : phase 1 i = 1 := by unfold phase;split <;> rfl
  rw [← per_symm n]
  funext j
  simp only [mulVec,dotProduct,transpose_apply,block,of_apply,hp,one_mul,sub_mul,
    mul_sub,sum_sub_distrib]
  congr 1
  refine sum_equiv (Equiv.addRight 1) (by simp) fun i _ => ?_
  rw [Equiv.coe_addRight,add_sub_cancel_right,next]

theorem f_gradient (hf : Frame B Q levels) (v : Vec (Fin n)) :
    (∑ a, (levels a)^2 * ((channel Q a *ᵥ v) ⬝ᵥ (channel Q a *ᵥ v))) =
      ∑ i, ((D (next i) - D i) *ᵥ v) ⬝ᵥ ((D (next i) - D i) *ᵥ v) := by
  simp only [channel_vec]
  rw [hf.squared.vector_form,by_component]
  have h (w : Fin n → ℝ) :
      w ⬝ᵥ (B*B) *ᵥ w = ∑ i, (w (next i) - w i) * (w (next i) - w i) := by
    rw [← mulVec_mulVec,move,per_symm,block_diff,
      dot_orthogonal (mul_eq_one_comm.mp (periodic_orthogonal n)),dotProduct]
    symm
    refine sum_equiv (Equiv.addRight 1) (by simp) fun i _ => ?_
    rw [Equiv.coe_addRight,add_sub_cancel_right,next]
  simp only [h]
  simp only [sub_mulVec,dotProduct,Pi.sub_apply]
  rw [sum_comm]

end Cycles.Spin
