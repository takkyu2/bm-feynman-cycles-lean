module

public import Cycles.Boundary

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

theorem a_step (hi : i.val+1 ≠ n) : S * majA i = majA (next i) * X₀ * S := by
  apply mulVec_injective;funext f x
  simp only [majA,stringOp,← mulVec_mulVec,zed_vec,shift_vec,mask_vec,ex_vec]
  change sign (x (next i)) * _ = _
  congr 2
  funext j
  have hj := next_val j
  have he := next_val i
  unfold next at hj he
  rw [ite_eq_right hi] at he
  simp only [turn,rev,mem_Iio,mem_singleton,Fin.lt_def,Fin.ext_iff,Fin.val_zero,next]
  have hz : (0:Fin n).val = 0 := rfl
  split at hj <;> split_ifs <;> (try simp only [Bool.not_not]) <;> omega

theorem a_cut (hi : i.val+1 = n) : S * majA i = majA 0 * X₀ * P * S := by
  have he : i + 1 = 0 := Fin.ext (by rw [← next,next_val,ite_eq_left hi,Fin.val_zero])
  apply mulVec_injective;funext f x
  simp only [majA,stringOp,← mulVec_mulVec,zed_vec,shift_vec,mask_vec,ex_vec,parity,he]
  congr 2;funext j
  have hj := next_val j
  unfold next at hj
  simp only [turn,rev,mem_Iio,mem_singleton,Fin.lt_def,Fin.ext_iff,Fin.val_zero,mem_univ,
    ite_true,not_lt_zero,ite_false]
  have hz : (0:Fin n).val = 0 := rfl
  split at hj <;> split_ifs <;> (try simp only [Bool.not_not]) <;> omega

theorem f_a (i : Fin n) : fShift n * majA i = majA (next i) * fShift n := by
  rw [fShift,mul_assoc]
  by_cases hi : i.val+1 = n
  · have he : next i = 0 := Fin.ext (by rw [next_val,ite_eq_left hi,Fin.val_zero])
    rw [a_cut hi,he,← mul_assoc,← mul_assoc,← mul_assoc,repair_seam,mul_assoc]
  have he : next i ≠ 0 := by rw [ne_eq,Fin.ext_iff,next_val,ite_eq_right hi,Fin.val_zero];omega
  rw [a_step hi,← mul_assoc,← mul_assoc,repair_interior he,mul_assoc]

theorem f_x (i : Fin n) : fShift n * ex i = ex (next i) * fShift n := by
  rw [fShift,mul_assoc,shift_x,← mul_assoc,repair_ex,mul_assoc,next]

theorem f_b (i : Fin n) : fShift n * majB i = majB (next i) * fShift n := by
  have hb (j : Fin n) : majB j = majA j * ex j := by rw [← ab_eq,← mul_assoc,majA_sq,one_mul]
  rw [hb,hb (next i),← mul_assoc,f_a,mul_assoc,f_x,mul_assoc]

theorem f_lower (i : Fin n) :
    fShift n * lowerOp (periodic n) i = lowerOp (periodic n) (next i) * fShift n := by
  rw [lowerOp,lowerOp,mul_sub,sub_mul,f_b,rotated,rotated,Finset.mul_sum,Finset.sum_mul]
  congr 1
  refine sum_equiv (Equiv.addRight 1) (by simp) fun j _ => ?_
  rw [Equiv.coe_addRight,Matrix.mul_smul,Matrix.smul_mul,f_a]
  simp only [periodic,of_apply,slope_mod,next,add_sub_add_right_eq_sub]

theorem f_free (n : ℕ) [NeZero n] :
    fShift n * free n 1 = free n 1 * fShift n := by
  rw [free,Finset.mul_sum,Finset.sum_mul]
  refine sum_equiv (Equiv.addRight 1) (by simp) fun j _ => ?_
  have hp (i : Fin n) : phase 1 i = 1 := by unfold phase;split <;> rfl
  simp only [hp,one_smul,Equiv.coe_addRight,← mul_assoc,f_b]
  rw [mul_assoc,mul_sub,f_a,f_a,← sub_mul,← mul_assoc]
  rfl

end Cycles.Spin
