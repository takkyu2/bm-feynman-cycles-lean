module

public import Cycles.Cauchy

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

open Real
variable [NeZero n]

def arc (n k : ℕ) := kernelZ n ((k:ℝ)-1)

theorem arc_ne (n k : ℕ) [NeZero n] : arc n k ≠ 0 := by
  simpa only [arc,Int.cast_sub,Int.cast_natCast,Int.cast_one] using
    kernel_nonzero (n := n) ((k:ℤ)-1)

theorem arc_pos {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) : 0 < arc n j := by
  have he : 0 ≤ (j:ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hj)
  have h := theta_range (n := n) he (by rw [sub_add_cancel];exact_mod_cast hn)
  exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2

omit [NeZero n] in
theorem arc_succ (n k : ℕ) : arc n (k+1) = kernelZ n k := by simp [arc]

omit [NeZero n] in
theorem arc_first (n : ℕ) : arc n 0 = -arc n 1 := by
  rw [show 1 = 0+1 from rfl,arc_succ,arc,kernelZ,kernelZ,show ((0:ℕ):ℝ)-1 = -((0:ℕ):ℝ)-1 by simp,
    theta_neg,sin_neg]

omit [NeZero n] in
theorem mirror (n : ℕ) (x : ℝ) : kernelZ n (-x-1) = -kernelZ n x := by
  rw [kernelZ,kernelZ,theta_neg,sin_neg]

omit [NeZero n] in
theorem jump_zero (n k : ℕ) : jumpZ n 0 (k+1) =
    sin (((k:ℝ)+1)*mesh n)^2 / (arc n (k+1) * arc n (k+2)) := by
  rw [jumpZ,arc_succ,arc_succ,Int.cast_zero,Nat.cast_add,Nat.cast_one,zero_add,
    show 0-((k:ℝ)+1) = -k-1 by ring,mirror,neg_mul,neg_div_neg_eq]

omit [NeZero n] in
theorem jump_neg (n k : ℕ) : jumpZ n (-2) (k+1) =
    sin (((k:ℝ)+1)*mesh n)^2 / (arc n (k+3) * arc n k) := by
  rw [jumpZ,Int.cast_neg,Int.cast_ofNat,Nat.cast_add,Nat.cast_one,
    show -2-((k:ℝ)+1) = -(((k+3:ℕ):ℝ)-1)-1 by push_cast;ring,
    show -2+((k:ℝ)+1) = k-1 by ring,mirror,neg_mul,neg_div_neg_eq];rfl

omit [NeZero n] in
theorem step_succ (n k : ℕ) (a : ℤ) :
    stepZ n a (k+1) = stepZ n a k * jumpZ n a (k+1) := by
  rw [stepZ,stepZ,prod_range_succ,mul_assoc]

theorem step_ratio (k : ℕ) :
    stepZ n (-2) k = stepZ n 0 k * (arc n k/arc n (k+2)) := by
  have hn := count_pos n
  induction k with
  | zero =>
    rw [stepZ,stepZ,prod_range_zero,prod_range_zero,mul_one,mul_one,entryZ,entryZ,Int.cast_zero,Int.cast_neg,
      Int.cast_ofNat,arc_first,show kernelZ n (-2) = -arc n 2 by
        rw [arc,← mirror];norm_num,show kernelZ n 0 = arc n 1 by simp [arc]]
    have h := arc_ne n 1
    have h' := arc_ne n 2
    norm_num;field_simp
  | succ k ih =>
    rw [step_succ,step_succ,ih,jump_zero,jump_neg]
    have h₀ := arc_ne n k
    have h₁ := arc_ne n (k+1)
    have h₂ := arc_ne n (k+2)
    have h₃ := arc_ne n (k+3)
    field_simp

theorem spatial_step (k : ℕ) : spatial n (k+1) = stepZ n 0 k * spatial n k := table_step 0 _

theorem temporal_ratio (k : ℕ) :
    temporal n k = -(arc n 1)^2 / (arc n k * arc n (k+1)) * spatial n k := by
  induction k with
  | zero =>
    have h := arc_ne n 1
    rw [temporal,spatial,Matrix.det_fin_zero,Matrix.det_fin_zero,arc_first]
    norm_num;field_simp
  | succ k ih =>
    have h₀ := arc_ne n k
    have h₁ := arc_ne n (k+1)
    have h₂ := arc_ne n (k+2)
    rw [show temporal n (k+1) = stepZ n (-2) k * temporal n k from table_step _ _,
      spatial_step,step_ratio,ih]
    field_simp

end Cycles.Spin
