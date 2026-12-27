module

public import Cycles.RingGap

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

theorem bb_car (i j : Fin n) :
    majB i * majB j + majB j * majB i =
      if i = j then (-2:ℝ) • (1 : Mat (Fin n)) else 0 := by
  by_cases he : i = j
  · subst j;rw [majB_sq,ite_eq_left rfl,neg_smul,two_smul,neg_add]
  rw [bb_anti he,neg_add_cancel,ite_eq_right he]

theorem rot_a (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rotated U i * majA j + majA j * rotated U i = (2*U i j) • (1 : Mat (Fin n)) := by
  simp only [rotated,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_add_distrib,← smul_add,aa_car,smul_ite,smul_zero,smul_smul,sum_ite_eq',
    mem_univ,ite_true,mul_comm (2:ℝ)]

theorem lower_a (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    lowerOp U i * majA j + majA j * lowerOp U i = (2*U i j) • (1 : Mat (Fin n)) := by
  rw [lowerOp,sub_mul,mul_sub,ab_anti,← rot_a];abel

theorem lower_b (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    lowerOp U i * majB j + majB j * lowerOp U i =
      if i = j then (2:ℝ) • (1 : Mat (Fin n)) else 0 := by
  rw [lowerOp,sub_mul,mul_sub,rot_b]
  have he := bb_car i j
  split <;> rename_i h
  · rw [ite_eq_left h,neg_smul] at he
    rw [← neg_neg ((2:ℝ) • (1:Mat (Fin n))),← he];abel
  rw [ite_eq_right h] at he
  rw [eq_neg_of_add_eq_zero_left he];abel

theorem lower_lower (hu : U * Uᵀ = 1) (i j : Fin n) :
    lowerOp U i * lowerOp U j + lowerOp U j * lowerOp U i = 0 := by
  rw [lowerOp,lowerOp,sub_mul,sub_mul,mul_sub,mul_sub,mul_sub,mul_sub,rot_b,rot_b]
  have he : rotated U i * rotated U j + rotated U j * rotated U i =
      -(majB i * majB j + majB j * majB i) := by
    rw [rot_car hu,bb_car];split <;> simp
  rw [eq_sub_of_add_eq he];abel

theorem lower_adj (hu : U * Uᵀ = 1) (i j : Fin n) :
    lowerOp U i * (lowerOp U j)ᵀ + (lowerOp U j)ᵀ * lowerOp U i =
      if i = j then (4:ℝ) • (1 : Mat (Fin n)) else 0 := by
  have he : (lowerOp U j)ᵀ = lowerOp U j + (majB j + majB j) := by
    rw [lowerOp,transpose_sub,rot_t,majB_t];abel
  rw [he,mul_add,add_mul,mul_add,add_mul,add_add_add_comm,lower_lower hu,zero_add,
    add_add_add_comm,lower_b]
  split
  · rw [← add_smul];norm_num
  rw [add_zero]

theorem lower_kill [NeZero n] (hu : Ground n u) (i : Fin n) :
    lowerOp (anti n) i *ᵥ u = 0 := by
  rw [lowerOp,sub_mulVec,hu.2.2.2.2.1,sub_self]

theorem adj_raise (h : lowerOp U i *ᵥ v = 0) :
    (lowerOp U i)ᵀ *ᵥ v = (2:ℝ) • (majB i *ᵥ v) := by
  rw [lowerOp,sub_mulVec,sub_eq_zero] at h
  rw [lowerOp,transpose_sub,rot_t,majB_t,sub_mulVec,neg_mulVec,h,sub_neg_eq_add,two_smul]

end Cycles.Spin
