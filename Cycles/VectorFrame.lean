module

public import Cycles.Rotate

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

variable {Y : Type} [Fintype Y]

omit [DecidableEq X] in
theorem by_component (H : Matrix X X ℝ) (v : X → Y → ℝ) :
    ∑ i, ∑ j, H i j * (v i ⬝ᵥ v j) =
      ∑ y, (fun i => v i y) ⬝ᵥ H *ᵥ (fun i => v i y) := by
  simp only [dotProduct,mul_sum,mulVec]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun y i => ∑ j, v i y * (H i j * v j y))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm];exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring

variable (U) in
def mix (v : X → Y → ℝ) (a : X) : Y → ℝ := ∑ i, U i a • v i

omit [DecidableEq X] [Fintype Y] in
theorem mix_at (U : Matrix X X ℝ) (v : X → Y → ℝ) (a : X) (y : Y) :
    mix U v a y = (Uᵀ *ᵥ fun i => v i y) a := by
  simp only [mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,transpose_apply]

theorem Frame.vector_form (hf : Frame H U d) (w : X → Y → ℝ) :
    ∑ a, d a * (mix U w a ⬝ᵥ mix U w a) = ∑ i, ∑ j, H i j * (w i ⬝ᵥ w j) := by
  rw [by_component,hf.2]
  simp only [form_diag]
  rw [sum_comm (f:=fun y a => d a * ((Uᵀ *ᵥ fun i => w i y) a)^2)]
  refine sum_congr rfl fun a _ => ?_
  simp only [dotProduct,mul_sum,mix_at,sq]

theorem Frame.vector_norm (hf : Frame H U d) (w : X → Y → ℝ) :
    ∑ a, mix U w a ⬝ᵥ mix U w a = ∑ i, w i ⬝ᵥ w i := by
  have h : Frame 1 U (fun _ => 1) := ⟨hf.1,by rw [diagonal_one,mul_one,hf.right]⟩
  simpa only [one_mul,Matrix.one_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] using
    h.vector_form w

theorem Frame.squared (hf : Frame H U d) : Frame (H * H) U (fun a => d a ^ 2) := by
  refine ⟨hf.1,?_⟩
  rw [hf.2,mul_assoc,← mul_assoc Uᵀ,← mul_assoc Uᵀ,hf.1,one_mul,← mul_assoc,
    mul_assoc U,diagonal_mul_diagonal]
  simp only [sq]

theorem dot_orthogonal (h : Uᵀ*U = 1) (v w : X → ℝ) :
    (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = v ⬝ᵥ w := by
  rw [move,mulVec_mulVec,h,one_mulVec]

end Cycles.RForm
