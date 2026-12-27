module

public import Cycles.Jordan

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix
variable {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}

def rotated (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :=
  ∑ j, U i j • majA j

theorem rot_t (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : (rotated U i)ᵀ = rotated U i := by
  simp only [rotated,transpose_sum,transpose_smul,majA_t]

theorem rot_car (h : U * Uᵀ = 1) (i j : Fin n) :
    rotated U i * rotated U j + rotated U j * rotated U i =
      if i = j then (2:ℝ) • (1 : Mat (Fin n)) else 0 := by
  have ht : ∑ k, U i k * U j k = if i = j then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply]
      using congrFun (congrFun h i) j
  unfold rotated
  rw [sum_mul,mul_sum,← sum_add_distrib]
  have hi (k : Fin n) (_ : k ∈ univ) :
      (U i k • majA k) * (∑ l, U j l • majA l) +
      (∑ l, U j l • majA l) * (U i k • majA k) =
      (U i k*U j k) • ((2:ℝ) • (1:Mat (Fin n))) := by
    rw [Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
    have he (l : Fin n) : U i k • majA k * (U j l • majA l) +
        U j l • majA l * (U i k • majA k) =
        (U i k*U j l) • (if k = l then (2:ℝ) • (1:Mat (Fin n)) else 0) := by
      rw [← aa_car,smul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_smul,smul_smul,smul_smul,mul_comm (U j l)]
    rw [sum_eq_single k]
    · rw [he,ite_eq_left rfl]
    · intro l _ hl
      rw [he,ite_eq_right hl.symm,smul_zero]
    · simp
  rw [sum_congr rfl hi,← sum_smul,ht]
  split <;> simp

theorem rot_sq (h : U * Uᵀ = 1) (i : Fin n) : rotated U i * rotated U i = 1 := by
  have he := rot_car h i i
  rw [ite_eq_left rfl,two_smul] at he
  ext a b
  have hh := congrFun (congrFun he a) b
  simp only [Matrix.add_apply] at hh
  linarith

theorem rot_anti (h : U * Uᵀ = 1) {i j : Fin n} (hn : i ≠ j) :
    rotated U i * rotated U j = -(rotated U j * rotated U i) :=
  eq_neg_of_add_eq_zero_left ((rot_car h i j).trans (ite_eq_right hn))

theorem rot_b (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rotated U i * majB j = -(majB j * rotated U i) := by
  simp only [rotated,sum_mul,mul_sum,Matrix.smul_mul,Matrix.mul_smul,ab_anti,smul_neg,sum_neg_distrib]

theorem rot_inv (h : U * Uᵀ = 1) (j : Fin n) : ∑ i, U i j • rotated U i = majA j := by
  have hh : Uᵀ * U = 1 := mul_eq_one_comm.mp h
  simp only [rotated,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  have he (l : Fin n) : ∑ i, U i j * U i l = if j = l then 1 else 0 := by
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] using congrFun (congrFun hh j) l
  simp only [← sum_smul,he,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

def modeSign (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) := majB i * rotated U i

theorem mode_t (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (modeSign U i)ᵀ = modeSign U i := by
  rw [modeSign,transpose_mul,majB_t,rot_t,mul_neg,rot_b,neg_neg]

theorem mode_sq (h : U * Uᵀ = 1) (i : Fin n) : modeSign U i * modeSign U i = 1 := by
  rw [modeSign,mul_assoc,← mul_assoc (rotated U i),rot_b,neg_mul,mul_neg,mul_assoc,
    rot_sq h,mul_one,majB_sq,neg_neg]

theorem mode_same (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    modeSign U i * majB i = -(majB i * modeSign U i) := by
  rw [modeSign,mul_assoc,rot_b,mul_neg]

theorem mode_other (U : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (h : i ≠ j) :
    modeSign U i * majB j = majB j * modeSign U i := by
  rw [modeSign,mul_assoc,rot_b,mul_neg,← mul_assoc,bb_anti h,neg_mul,neg_neg,mul_assoc]

theorem mode_comm (h : U * Uᵀ = 1) (i j : Fin n) :
    modeSign U i * modeSign U j = modeSign U j * modeSign U i := by
  by_cases hn : i = j
  · rw [hn]
  have hc : modeSign U i * rotated U j = rotated U j * modeSign U i := by
    rw [modeSign,mul_assoc,rot_anti h hn,mul_neg,← mul_assoc,← neg_mul,← rot_b,mul_assoc]
  change modeSign U i * (majB j * rotated U j) = majB j * rotated U j * modeSign U i
  rw [← mul_assoc,mode_other U hn,mul_assoc,hc,← mul_assoc]

end Cycles.Spin
