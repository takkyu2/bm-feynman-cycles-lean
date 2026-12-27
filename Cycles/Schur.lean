module

public import Cycles.Equal

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

theorem schur_first (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hp : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin k =>
      A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ).det := by
  let w (i : Fin (k+1)) := if i = 0 then (0:ℝ) else -(A i 0 / A 0 0)
  let v (i : Fin (k+1)) := if i = 0 then (1:ℝ) else 0
  let B := 1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit v
  have hd : B.det = 1 := by
    unfold B
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp [v,dotProduct,ite_mul,show w 0 = 0 by simp [w]]
  have he (i j) : (B * A) i j = A i j + w i * A 0 j := by
    unfold B
    rw [add_mul,one_mul,Matrix.add_apply,Matrix.mul_apply]
    simp [Matrix.mul_apply,v,Matrix.replicateCol,Matrix.replicateRow,ite_mul,mul_ite]
  have hc (i : Fin k) : (B * A) i.succ 0 = 0 := by
    simp [he,w,div_mul_cancel₀ _ hp]
  have hf : (B*A).submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin k => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ := by
    ext i j; simp [he,w,sub_eq_add_neg]
  conv_lhs => rw [← one_mul A.det,← hd,← det_mul,det_succ_column_zero,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,hf,hc,mul_zero,zero_mul,
    sum_const_zero,add_zero,he,w,ite_eq_left]

theorem schur_product (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hp : A 0 0 ≠ 0)
    (B : Matrix (Fin k) (Fin k) ℝ) (f g : Fin k → ℝ)
    (he : ∀ i j : Fin k, A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ =
      f i * (g j * B i j)) :
    A.det = (A 0 0 * ∏ i, (f i * g i)) * B.det := by
  rw [schur_first A hp,show (Matrix.of fun i j : Fin k =>
    A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ) =
      Matrix.of fun i j => f i * (Matrix.of fun s t => g t * B s t) i j by
        ext i j;exact he i j,det_mul_column,det_mul_row,prod_mul_distrib]
  ring

end Cycles.Spin
