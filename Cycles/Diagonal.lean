module

public import Cycles.RealForm

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem swap_double {F : X → X → ℝ} : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := sum_comm

theorem symm_bound {A : Matrix X X ℝ} (h : Aᵀ = A) (B : X → X → ℝ) (f : X → ℝ)
    (hij : ∀ i j, A i j * (f i + f j) ≤ B i j + B j i) :
    ∑ i, (∑ j, A i j) * f i ≤ ∑ i, ∑ j, B i j := by
  have he (i j : X) : A i j * f j = A j i * f j := by
    rw [show A i j = A j i by exact congrFun (congrFun h j) i]
  have ha := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hij i j
  simp only [mul_add,sum_add_distrib] at ha
  have h₁ : (∑ i, ∑ j, A i j * f j) = ∑ i, ∑ j, A i j * f i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => he i j
  rw [h₁,swap_double (F:=B)] at ha
  simp only [sum_mul]
  linarith

theorem diagonal_form {A : Matrix X X ℝ} (h : Aᵀ = A) {d : ℝ}
    (hd : ∀ i, (∑ j, |A i j|) ≤ 2*A i i - d) (v : X → Y → ℝ) :
    d * ∑ i, v i ⬝ᵥ v i ≤ ∑ i, ∑ j, A i j * (v i ⬝ᵥ v j) := by
  let M : Matrix X X ℝ := Matrix.of fun i j => (if i = j then 2*A i i else 0) - |A i j|
  have ht (i j : X) : A j i = A i j := congrFun (congrFun h i) j
  have hm : Mᵀ = M := by
    ext i j
    by_cases he : i = j
    · rw [he,transpose_apply]
    simp only [M,transpose_apply,Matrix.of_apply,ite_eq_right he,ite_eq_right (Ne.symm he),ht i j]
  refine le_trans ?_ (symm_bound hm (fun i j => A i j * (v i ⬝ᵥ v j)) (fun i => v i ⬝ᵥ v i) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nn _)
    simp only [M,Matrix.of_apply,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
    linarith only [hd i]
  intro i j
  rw [ht i j,dotProduct_comm (v j) (v i)]
  by_cases he : i = j
  · subst j
    have ha : M i i ≤ A i i := by
      simp only [M,Matrix.of_apply,ite_true]
      linarith only [le_abs_self (A i i)]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nn _) (sq_nn _))
  simp only [M,Matrix.of_apply,ite_eq_right he,zero_sub]
  have hq := mul_le_mul_of_nonneg_left (twice (v i) (v j)) (abs_nonneg (A i j))
  have hl := neg_le_abs (A i j * (v i ⬝ᵥ v j))
  rw [abs_mul] at hl
  linarith

end Cycles.RForm
