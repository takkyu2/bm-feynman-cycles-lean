module

public import Cycles.Law

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

open scoped ComplexConjugate
open CForm (n2 unit)
variable {t s z : ℝ} {p : Perm N}

variable {C D : Finset (Fin N)} {r x y : ℝ} {m : ℕ}

theorem shape_pos (hx : x < 1) : 0 < shape x 0 := by
  have ht : 0 < 1-x-0 := by linarith
  rw [shape,max_eq_right ht.le];positivity

theorem single_bounds (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (hx : 0 ≤ x) (hx' : x < 1) :
    ∀ᶠ L in atTop, shape x 0/8000000 ≤ I L (beta L) r a x / beta L ∧
      I L (beta L) r a x / beta L ≤ 41 * shape x 0 := by
  have hs := shape_pos hx'
  filter_upwards [mobility_near hr hr' a,Metric.tendsto_nhds.mp (single_limit hr hr' a hx)
    (shape x 0 / 8000000) (by positivity)] with L hm he
  rw [Real.dist_eq,sub_zero,abs_lt] at he
  constructor <;> linarith only [he.1,he.2,mul_le_mul_of_nonneg_right hm.1 hs.le,
    mul_le_mul_of_nonneg_right hm.2 hs.le,hs]

theorem winding_liminf (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (hx : 0 ≤ x) (hx' : x < 1) :
    0 < liminf (fun L => I L (beta L) r a x / beta L) atTop := by
  have h := single_bounds hr hr' a hx hx'
  exact lt_of_lt_of_le (div_pos (shape_pos hx') (by norm_num : (0:ℝ) < 8000000))
    (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (h.mono fun _ ht => ht.2))
      (h.mono fun _ ht => ht.1))

theorem denominator (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∀ᶠ L in atTop, 1/16000000 ≤ I L (beta L) r a 0 / beta L := by
  filter_upwards [single_bounds hr hr' a le_rfl zero_lt_one] with L h
  exact le_trans (show (1:ℝ)/16000000 ≤ shape 0 0/8000000 by norm_num [shape]) h.1

theorem wind_ratio (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun L => -J L (beta L) r a x y / I L (beta L) r a 0) atTop
      (𝓝 ((max 0 (1-x-y))^2)) := by
  let c := (max 0 (1-x-y))^2
  have h : Tendsto (fun L =>
      -J L (beta L) r a x y / beta L - c * (I L (beta L) r a 0 / beta L))
      atTop (𝓝 0) := by
    have h₀ := (cross_limit hr hr' a hx hy).neg.sub ((single_limit hr hr' a le_rfl).const_mul c)
    rw [mul_zero,neg_zero,sub_zero] at h₀
    refine h₀.congr' (Eventually.of_forall fun L => ?_)
    rw [show shape 0 0 = 1/2 by norm_num [shape],show shape x y = c/2 from rfl];ring
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [denominator hr hr' a,Metric.tendsto_nhds.mp h (ε*(1/16000000))
    (by positivity)] with L hL hl
  have hb := beta_pos L
  have hi : 0 < I L (beta L) r a 0 / beta L := lt_of_lt_of_le (by norm_num) hL
  rw [Real.dist_eq,sub_zero] at hl
  rw [Real.dist_eq,← div_div_div_cancel_right₀ hb.ne',div_sub' hi.ne',mul_comm (_ / beta L) (_ ^ 2),
    abs_div,abs_of_pos hi,div_lt_iff₀ hi]
  exact lt_of_lt_of_le hl (mul_le_mul_of_nonneg_left hL hε.le)

end Cycles.Mark
