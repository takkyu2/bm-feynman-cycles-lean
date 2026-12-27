module

public import Cycles.Trial

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

open scoped ComplexConjugate
open CForm (n2 unit)
variable {t s z : ℝ} {p : Perm N}

/-- One turn costs the physical period, then rescale diffusively. -/
def width (L : ℕ) : ℝ := (period L:ℝ) * Real.sqrt (beta L)

theorem width_ge (L : ℕ) : 1 ≤ width L := by
  have hp : (1:ℝ) ≤ period L := by exact_mod_cast period_pos L
  have hb : 1 ≤ beta L := one_le_pow₀ hp
  exact one_le_mul_of_one_le_of_one_le hp (Real.one_le_sqrt.mpr hb)

theorem width_pos (L : ℕ) : 0 < width L := lt_of_lt_of_le one_pos (width_ge L)

theorem width_sq (L : ℕ) : width L ^ 2 = (volume L:ℝ)*beta L := by
  rw [width,mul_pow,Real.sq_sqrt (beta_pos L).le,volume,Nat.cast_pow]

theorem phase_scale (L : ℕ) (z : ℝ) :
    beta L * (z / width L)^2 * volume L = z^2 := by
  have hv : (0:ℝ) < volume L := Nat.cast_pos.mpr (vol_pos L)
  have hb := beta_pos L
  rw [div_pow,width_sq];field_simp

theorem scale_gap (L : ℕ) : beta L * gap L = period L / (10000000000:ℝ) := by
  have hp : (0:ℝ) < period L := Nat.cast_pos.mpr (period_pos L)
  rw [beta,gap,volume,Nat.cast_pow];field_simp

theorem late_gap : ∀ᶠ L in atTop, 1000 ≤ beta L * gap L := by
  filter_upwards [period_top.eventually (eventually_ge_atTop 10000000000000)] with L h
  rw [scale_gap];linarith only [h]

theorem rate_small (hl : 1000 ≤ beta L * gap L) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1000*(z / width L)^2*volume L ≤ gap L := by
  apply le_of_mul_le_mul_left _ (beta_pos L)
  linarith only [hl,phase_scale L z,pow_le_one₀ hz hz' (n := 2)]

theorem exp_quad {x r : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hr : r ≤ 40*z^2) (hu : x ≤ r) (hl : r - x ≤ 600*z^3) :
    |Real.exp (-(x/2)) - (1-r/2)| ≤ 1000*z^3 := by
  have ht := Real.add_one_le_exp (-(x/2))
  have he : Real.exp (-(x/2)) ≤ 1 - x/2 + (x/2)^2 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    have hm : 0 ≤ 1 - x/2 + (x/2)^2 := by nlinarith [sq_nonneg (x-1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hm)
    linarith only [show 0 ≤ x^3 by positivity]
  have hs := pow_le_pow_left₀ hx (hu.trans hr) 2
  rw [abs_of_nonneg (by linarith only [ht,hu])]
  linarith only [he,hs,hl,mul_le_mul_of_nonneg_left hz' (pow_nonneg hz 3),
    pow_nonneg hz 3]

theorem scaled_lower {x r b δ : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ z) (hd : 0 ≤ δ) (hd' : δ ≤ z^2)
    (hb : b ≤ 56*z^2) (hr : r ≤ 40*z^2) (hu : x ≤ r)
    (hl : z*((1-δ)*r) ≤ z*(1+z)*x + (1+z)*(2*s^2*b + 2*b*δ)) :
    r - x ≤ 600*z^3 := by
  have ht : 2*s^2*b + 2*b*δ ≤ 224*z^4 := by
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg s),
      mul_le_mul_of_nonneg_right hb hd,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 2) (sq_nonneg z),
      mul_le_mul_of_nonneg_right hd' (sq_nonneg z)]
  have ht' : (1+z)*(2*s^2*b + 2*b*δ) ≤ 448*z^4 := by
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+z by positivity),
      mul_le_mul_of_nonneg_right hz' (pow_nonneg hz.le 4)]
  have hm : z*δ*r ≤ 40*z^4 := by
    linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hz.le hd),
      mul_le_mul_of_nonneg_left hd' (pow_nonneg hz.le 3),
      mul_le_mul_of_nonneg_right hz' (pow_nonneg hz.le 4)]
  apply le_of_mul_le_mul_left _ hz
  linarith only [hm,hl,ht',mul_le_mul_of_nonneg_left (hu.trans hr) (sq_nonneg z),
    pow_nonneg hz.le 4]

end Cycles.Mark
