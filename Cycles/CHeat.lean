module

public import Cycles.CFrame

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.CForm

open Matrix
open scoped ComplexConjugate Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
  {H U : Matrix X X ℂ} {d : X → ℝ} {u v : X → ℂ}

def kernel (H : Matrix X X ℂ) (t : ℝ) := NormedSpace.exp ((-t) • H)

theorem Frame.exp (h : Frame H U d) (t : ℝ) :
    kernel H t = U * diagonal (fun i => (Real.exp (-t*d i):ℂ)) * Uᴴ := by
  have hu : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv h.1
  have hi : IsUnit U := ⟨⟨U, Uᴴ, h.right, h.1⟩, rfl⟩
  rw [kernel,h.2,← hu,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul,
    Matrix.exp_conj _ _ hi,Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,Complex.real_smul,Complex.ofReal_exp,
    Complex.ofReal_mul,Complex.exp_eq_exp_ℂ]

def overlap (f : X → ℂ) (p : Equiv.Perm X) : ℝ :=
  ∑ x, (f x * conj (f (p x))).re

omit [DecidableEq X] in
theorem unchanged {p : Equiv.Perm X} (hv : ∀ x, v (p x) = v x) :
    overlap v p = n2 v := by
  simp only [overlap,hv,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,n2]

omit [DecidableEq X] in
theorem overlap_le (v : X → ℂ) (p : Equiv.Perm X) :
    |overlap v p| ≤ n2 v := by
  have he : ∑ x, ‖v (p x)‖^2 = n2 v := Equiv.sum_comp p fun x => ‖v x‖^2
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (x : X) : |(v x * conj (v (p x))).re| ≤ (‖v x‖^2 + ‖v (p x)‖^2)/2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,RCLike.norm_conj]
    nlinarith only [sq_nonneg (‖v x‖-‖v (p x)‖)]
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  rw [← sum_div,sum_add_distrib,he,show ∑ x, ‖v x‖^2 = n2 v from rfl];ring

def observe (H : Matrix X X ℂ) (t : ℝ) (p : Equiv.Perm X) :=
  ∑ x, (kernel H t x (p x)).re

theorem Frame.observe_eq (h : Frame H U d) (t : ℝ) (p : Equiv.Perm X) :
    observe H t p = ∑ i, Real.exp (-t*d i)*overlap (U.col i) p := by
  conv_lhs => rw [observe,h.exp];arg 2;ext;rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,
    conjTranspose_apply,Complex.star_def,Complex.re_sum,overlap,Finset.mul_sum,col_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [mul_comm _ (Real.exp (-(t)*d i):ℂ),mul_assoc,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem Frame.observe_one (h : Frame H U d) (t : ℝ) :
    observe H t 1 = ∑ i, Real.exp (-t*d i) := by
  rw [h.observe_eq]
  exact sum_congr rfl fun i _ => by rw [unchanged (by intro;rfl),h.unit,mul_one]

theorem Frame.remainder (h : Frame H U d) {t g : ℝ} (ht : 0 ≤ t) (p : Equiv.Perm X) (i : X)
    (hi : ∀ x, U.col i (p x) = U.col i x) (hg : ∀ j, j ≠ i → g ≤ d j) :
    |observe H t p - Real.exp (-t*d i)| ≤ Real.exp (-(t/2)*g)*observe H (t/2) 1 := by
  rw [h.observe_eq,h.observe_one,← sum_erase_add _ _ (mem_univ i),unchanged hi,h.unit,
    mul_one,add_sub_cancel_right,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset i _) (fun _ _ _ => by positivity)))
  intro j hj
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le ((overlap_le _ _).trans_eq
    (h.unit j))).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (hg j (mem_erase.mp hj).1) ht]

end Cycles.CForm
