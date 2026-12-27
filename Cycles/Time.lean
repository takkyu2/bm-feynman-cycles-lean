module

public import Cycles.Propagate

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

def shifted (H : Matrix X X ℝ) (e : ℝ) (u : X → ℝ) := H *ᵥ u - e • u

theorem prop_swap (hs : Hᵀ = H) (e t : ℝ) (u v : X → ℝ) :
    u ⬝ᵥ propagate H e t *ᵥ v = v ⬝ᵥ propagate H e t *ᵥ u := by
  rw [move,prop_symm hs,dotProduct_comm]

theorem prop_deriv (hs : Hᵀ = H) (e : ℝ) (u v : X → ℝ) (t : ℝ) :
    HasDerivAt (fun t => u ⬝ᵥ propagate H e t *ᵥ v)
      (-(u ⬝ᵥ propagate H e t *ᵥ shifted H e v)) t := by
  obtain ⟨U,d,h⟩ := RForm.split hs
  have he (i : X) : shifted H e v ⬝ᵥ U.col i = (d i-e) * (v ⬝ᵥ U.col i) := by
    rw [shifted,sub_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (H *ᵥ v),
      move,hs,h.eigen,smul_dotProduct,smul_eq_mul,dotProduct_comm (U.col i),sub_mul]
  simp only [h.corr,he,← sum_neg_distrib]
  refine HasDerivAt.fun_sum (A := fun i t => Real.exp (-t*(d i-e)) *
    ((u ⬝ᵥ U.col i)*(v ⬝ᵥ U.col i))) (fun i _ => ?_)
  convert ((((hasDerivAt_id' t).neg.mul_const (d i-e)).exp).mul_const
    ((u ⬝ᵥ U.col i)*(v ⬝ᵥ U.col i))) using 1
  simp only [Pi.neg_apply]
  ring

omit [Fintype X] [DecidableEq X] in
theorem from_rest {f g h : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s, HasDerivAt g (h s) s) (h₀ : g 0 = 0) (ht : 0 ≤ t)
    {c : ℝ} (hc : 0 ≤ c) (hh : ∀ s, 0 ≤ s → |h s| ≤ c) : |f t - f 0| ≤ c*t^2 := by
  have ht' (s) (hs : s ∈ Set.Icc 0 t) : |g s| ≤ c*t := by
    have he := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := h)
      (a := 0) (b := t) (C := c) (fun x _ => (hg x).hasDerivWithinAt)
      (fun x hx => (Real.norm_eq_abs _).trans_le (hh x hx.1)) s hs
    rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_left hs.2 hc)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := g)
    (a := 0) (b := t) (C := c*t) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => (Real.norm_eq_abs _).trans_le (ht' x ⟨hx.1,hx.2.le⟩)) t ⟨ht,le_rfl⟩
  rwa [Real.norm_eq_abs,sub_zero,mul_assoc,← sq] at he

theorem prop_bend (hs : Hᵀ = H) (e : ℝ) (u v : X → ℝ) (ht : 0 ≤ t)
    (h₀ : u ⬝ᵥ shifted H e v = 0)
    (hc : ∀ s, 0 ≤ s → |shifted H e u ⬝ᵥ propagate H e s *ᵥ shifted H e v| ≤
      |shifted H e u ⬝ᵥ shifted H e v|) :
    |u ⬝ᵥ propagate H e t *ᵥ v - u ⬝ᵥ v| ≤ |shifted H e u ⬝ᵥ shifted H e v| * t^2 := by
  have he (s : ℝ) :
      HasDerivAt (fun t => -(u ⬝ᵥ propagate H e t *ᵥ shifted H e v))
        (shifted H e u ⬝ᵥ propagate H e s *ᵥ shifted H e v) s := by
    simp_rw [prop_swap hs e _ u,prop_swap hs e _ (shifted H e u)]
    simpa only [neg_neg] using! (prop_deriv hs e (shifted H e v) u s).neg
  simpa only [prop_zero,one_mulVec] using from_rest (prop_deriv hs e u v) he
    (by rw [prop_zero,one_mulVec,h₀,neg_zero]) ht (abs_nonneg _) hc

end Cycles.RForm
