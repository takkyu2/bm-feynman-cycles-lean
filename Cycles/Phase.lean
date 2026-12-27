module

public import Mathlib

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.CForm

open scoped ComplexConjugate

def unit (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

theorem unit_zero : unit 0 = 1 := by simp [unit]
theorem unit_re (t : ℝ) : (unit t).re = Real.cos t := Complex.exp_ofReal_mul_I_re _
theorem unit_abs (t : ℝ) : ‖unit t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem unit_plus (s t : ℝ) : unit (s+t) = unit s * unit t := by
  rw [unit,unit,unit,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem unit_minus (s : ℝ) : unit (-s) = conj (unit s) := by
  simp [unit,← Complex.exp_conj]

theorem unit_dist (t : ℝ) : ‖unit t - 1‖^2 = 2*(1 - Real.cos t) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,unit_abs,
    Complex.normSq_one,map_one,mul_one,unit_re];ring

theorem unit_bound (t : ℝ) : ‖unit t - 1‖^2 ≤ t^2 := by
  rw [unit_dist]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := t)]

theorem unit_diff (s t : ℝ) : ‖unit t - unit s‖^2 ≤ (t-s)^2 := by
  have he : unit t - unit s = (unit (t-s)-1)*unit s := by
    rw [sub_mul,one_mul,← unit_plus,sub_add_cancel]
  rw [he,norm_mul,unit_abs,mul_one];exact unit_bound _

theorem unit_quad {s : ℝ} (hs : |s| ≤ 1) :
    ‖unit s - 1 - (s:ℂ)*Complex.I‖ ≤ s^2 := by
  have he : ‖(s:ℂ)*Complex.I‖ = |s| := by simp
  rw [unit]
  exact (Complex.norm_exp_sub_one_sub_id_le (he.le.trans hs)).trans_eq (by rw [he,sq_abs])

theorem square_add (u v : ℂ) :
    ‖u+v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  linarith only [sq_nonneg (‖u‖ - ‖v‖)]

theorem square_weighted (u v : ℂ) {z : ℝ} (hz : 0 ≤ z) :
    z*‖u+v‖^2 ≤ z*(1+z)*‖u‖^2 + (1+z)*‖v‖^2 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2)
    hz).trans ?_
  linarith only [sq_nonneg (z*‖u‖ - ‖v‖)]

theorem plain (x y : ℂ) {s t : ℝ} (hs : |s| ≤ t) :
    ‖y-x‖^2 ≤ 2*‖unit s*y-x‖^2 + 2*t^2*‖y‖^2 := by
  have ht := unit_bound s
  have hh := square_add (unit s*y-x) (-(unit s-1)*y)
  rw [show unit s*y-x + -(unit s-1)*y = y-x by ring,norm_mul,norm_neg,mul_pow] at hh
  have hl : ‖unit s - 1‖^2 ≤ t^2 :=
    ht.trans (by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hs _)
  linarith only [hh,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y‖)]

theorem linearize (x y r : ℂ) {s t z : ℝ} (hs : |s| ≤ t) (ht : t ≤ 1) (hz : 0 ≤ z) :
    z * ‖y - x + (s:ℂ)*Complex.I*r‖^2 ≤ z*(1+z)*‖unit s*y-x‖^2 +
      (1+z)*(2*t^4*‖y‖^2 + 2*t^2*‖y-r‖^2) := by
  let u := unit s - 1 - (s:ℂ)*Complex.I
  let v := -u*y + (-(s:ℂ)*Complex.I)*(y-r)
  have he : ‖v‖^2 ≤ 2*t^4*‖y‖^2 + 2*t^2*‖y-r‖^2 := by
    refine (square_add _ _).trans ?_
    rw [norm_mul,norm_neg,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one,mul_pow,mul_pow,← mul_assoc (2:ℝ),← mul_assoc (2:ℝ)]
    have hm : ‖u‖ ≤ t^2 := (unit_quad (hs.trans ht)).trans
      (by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hs _)
    have ht' : ‖u‖^2 ≤ t^4 := (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq (by ring)
    gcongr
  have hl : y - x + (s:ℂ)*Complex.I*r = unit s*y-x + v := by unfold v u;ring
  rw [hl]
  exact (square_weighted _ _ hz).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left he (by positivity)) _)

end Cycles.CForm
