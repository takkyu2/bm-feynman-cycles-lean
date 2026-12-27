module

public import Cycles.Probability

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Rank

theorem Mark.probability (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) (x c : ℝ) :
    0 ≤ Path.average L t r a (Path.opposed L x c) ∧
    Path.average L t r a (Path.opposed L x c) ≤ 1 := by
  have hz := Z_pos L r ht
  rw [Path.average]
  refine ⟨div_nonneg (tsum_nonneg (Path.layer_pos L ht r a (fun _ => Mark.event_nn L x c))) hz.le,
    (div_le_one hz).mpr ?_⟩
  refine hasSum_le ?_ (Path.grand L ht r a (Mark.event_growth L x c)).summable.hasSum
    (Path.grand_sum L t r a)
  intro k
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (Path.coeff_nonneg s ht r k)
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => sum_le_sum fun X _ =>
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Path.closed_nonneg _ _ _)) (by positivity)
  rw [Path.opposed];split <;> norm_num

theorem winding_scale {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∃ d : ℕ → ℝ, (∀ᶠ L in atTop, 1/4000000 ≤ d L ∧ d L ≤ 40) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        Tendsto (fun L => Path.I L (beta L) r a x / beta L - d L * ((max 0 (1-x))^2/2))
          atTop (𝓝 0) ∧
        Tendsto (fun L => Path.J L (beta L) r a x y / beta L + d L * ((max 0 (1-x-y))^2/2))
          atTop (𝓝 0) := by
  refine ⟨fun L => Mark.mobility L r a,Mark.mobility_near hr hr' a,fun x y hx hy => ⟨?_,?_⟩⟩
  · simpa only [Mark.shape,sub_zero] using Mark.single_limit hr hr' a hx
  simpa only [Mark.shape,neg_mul,sub_neg_eq_add] using Mark.cross_limit hr hr' a hx hy

theorem winding_growth {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    0 < liminf (fun L => Path.I L (beta L) r a x / beta L) atTop :=
  Mark.winding_liminf hr hr' a hx hx'

theorem winding_ratio {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun L => -Path.J L (beta L) r a x y / Path.I L (beta L) r a 0)
      atTop (𝓝 ((max 0 (1-x-y))^2)) :=
  Mark.wind_ratio hr hr' a hx hy

theorem opposite_winding {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) :
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      Path.average L (beta L) r a (Path.opposed L x c)) atTop := by
  let z := x^2 / 200000000000
  have hz : 0 < z := by unfold z;positivity
  have hz' : z ≤ 1 := by unfold z;nlinarith [sq_nonneg (x-1/2)]
  have he := Mark.all_events hr hr' a hx hx' hz hz' (by unfold z;linarith)
  have hs : 0 < Mark.shape x x := by
    have ht : 0 < 1-x-x := by linarith
    rw [Mark.shape,max_eq_right ht.le];positivity
  refine ⟨z^2,by positivity,lt_of_lt_of_le (by positivity : 0 < z^3/16 * Mark.shape x x)
    (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le (x := 1) atTop ?_) he)⟩
  exact Eventually.of_forall fun L => (Mark.probability L (beta_pos L).le r a x (z^2)).2

end Cycles
