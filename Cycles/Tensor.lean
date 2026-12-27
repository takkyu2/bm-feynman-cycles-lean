module

public import Cycles.Modes

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  [DecidableEq I] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem factor (e : X ≃ (I → Y)) (f : I → Y → ℝ) :
    (∑ x, ∏ i, f i (e x i)) = ∏ i, ∑ y, f i y := by
  rw [Fintype.prod_sum]
  exact Equiv.sum_comp e (fun u => ∏ i, f i (u i))

def tensor (e : X ≃ (I → Y)) (f : I → Y → ℝ) (x : X) := ∏ i, f i (e x i)

def tensors (e : X ≃ (I → Y)) (A : Matrix Y Y ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => ∏ i, A (e x i) (e y i)

def multi (e : X ≃ (I → Y)) (d : Y → ℝ) (x : X) := ∑ i, d (e x i)

omit [DecidableEq X] [DecidableEq Y] in
theorem tensor_dot (e : X ≃ (I → Y)) (f g : I → Y → ℝ) :
    tensor e f ⬝ᵥ tensor e g = ∏ i, f i ⬝ᵥ g i := by
  simp only [dotProduct,tensor,← prod_mul_distrib]
  exact factor e (fun i y => f i y * g i y)

omit [DecidableEq X] [DecidableEq Y] in
theorem tensor_apply (e : X ≃ (I → Y)) (A : Matrix Y Y ℝ) (f : I → Y → ℝ) :
    tensors e A *ᵥ tensor e f = tensor e (fun i => A *ᵥ f i) := by
  funext x
  simp only [mulVec,dotProduct,tensors,Matrix.of_apply,tensor,← prod_mul_distrib]
  exact factor e (fun i y => A (e x i) y * f i y)

omit [DecidableEq X] [DecidableEq Y] in
theorem tensors_mul (e : X ≃ (I → Y)) (A B : Matrix Y Y ℝ) :
    tensors e A * tensors e B = tensors e (A * B) := by
  ext x y
  simp only [tensors,Matrix.of_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact factor e (fun i z => A (e x i) z * B z (e y i))

omit [Fintype X] [Fintype Y] [DecidableEq I] in
theorem tensors_diag (e : X ≃ (I → Y)) (f : Y → ℝ) :
    tensors e (diagonal f) = diagonal (fun x => ∏ i, f (e x i)) := by
  ext x y
  simp only [tensors,Matrix.of_apply,Matrix.diagonal_apply,Fintype.prod_ite_zero,
    ← funext_iff,e.injective.eq_iff]

theorem tensors_orthogonal (e : X ≃ (I → Y)) {A : Matrix Y Y ℝ} (h : Aᵀ*A = 1) :
    (tensors e A)ᵀ * tensors e A = 1 := by
  change tensors e Aᵀ * tensors e A = _
  rw [tensors_mul,h,← diagonal_one,tensors_diag]
  simp

theorem tensors_frame (e : X ≃ (I → Y)) {A : Matrix Y Y ℝ} (h : Aᵀ*A = 1)
    {H : Matrix X X ℝ} {d : Y → ℝ}
    (he : ∀ y, H *ᵥ (tensors e A).col y = multi e d y • (tensors e A).col y) :
    Frame H (tensors e A) (multi e d) := by
  have ht := tensors_orthogonal e h
  refine ⟨ht,?_⟩
  have hm : H * tensors e A = tensors e A * diagonal (multi e d) := by
    ext x y
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (he y) x
  rw [← hm,Matrix.mul_assoc,mul_eq_one_comm.mp ht,mul_one]

theorem tensors_heat (e : X ≃ (I → Y)) {A U : Matrix Y Y ℝ}
    {H : Matrix X X ℝ} {d : Y → ℝ} (ha : Frame A U d)
    (h : Frame H (tensors e U) (multi e d)) (t : ℝ) :
    heat t H = tensors e (heat t A) := by
  rw [h.heat,ha.heat,← tensors_mul,← tensors_mul,tensors_diag]
  simp only [multi,mul_sum,Real.exp_sum]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem tensors_trace (e : X ≃ (I → Y)) (A : Matrix Y Y ℝ) :
    (tensors e A).trace = A.trace ^ (Fintype.card I) := by
  have h := factor e (fun _ y => A y y)
  rw [prod_const,card_univ] at h
  exact h

end Cycles.RForm
