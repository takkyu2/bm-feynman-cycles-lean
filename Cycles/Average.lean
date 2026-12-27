module

public import Cycles.Winding
public import Cycles.Moment
public import Cycles.Pressure

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank
variable {L N m k : ℕ} {s : State L} {F : Statistic} {t r b : ℝ}

def Growth (F : Statistic) (b : ℝ) (m : ℕ) :=
  0 ≤ b ∧ ∀ n π d, |F n π d| ≤ b * (∑ i, |(d i:ℝ)|)^m

def term (s : State L) (t r : ℝ) (a : Bool) (F : Statistic) (k : ℕ) :=
  coeff s t r k * slice s (number s) a F k

def value (s : State L) (t r : ℝ) (a : Bool) (F : Statistic) :=
  ∑' k, term s t r a F k

def regular (L : ℕ) (t r : ℝ) (a : Bool) (F : Statistic) :=
  (∑ s : State L, if penalty s = 0 then value s t r a F else 0) / Z L t r

theorem slice_abs (h : number s = N) (a : Bool) (hF : Growth F b m) (k : ℕ) :
    |slice s N a F k| ≤ (driver L ^ k) s s * (b * k^m : ℝ) := by
  rw [← projection h a,slice,slice,abs_div,abs_of_nonneg (show (0:ℝ) ≤ N.factorial by positivity),
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun π _ => ?_)
  rw [sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun X _ => ?_)
  rw [sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun w _ => ?_)
  rw [abs_mul,abs_of_nonneg (closed_nonneg _ _ _),mul_one]
  exact mul_le_mul_of_nonneg_left ((hF.2 _ _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (cost _ _ _) _) hF.1))
    (closed_nonneg _ _ _)

theorem term_bound (s : State L) (ht : 0 ≤ t) (r : ℝ) (a : Bool)
    (hF : Growth F b m) (k : ℕ) :
    |term s t r a F k| ≤ b * ((k:ℝ)^m * mass s t r k) := by
  rw [term,abs_mul,abs_of_nonneg (coeff_nonneg _ ht _ _)]
  exact (mul_le_mul_of_nonneg_left (slice_abs (s:=s) rfl a hF k)
    (coeff_nonneg s ht r k)).trans_eq (by unfold mass;ring)

theorem summable_term (s : State L) (ht : 0 ≤ t) (r : ℝ) (a : Bool)
    (hF : Growth F b m) : Summable (term s t r a F) := by
  refine Summable.of_norm_bounded ((moment s ht r m).1.mul_left b) fun k => ?_
  rw [Real.norm_eq_abs]
  exact term_bound s ht r a hF k

theorem value_bound (s : State L) (ht : 0 ≤ t) (r : ℝ) (a : Bool)
    (hF : Growth F b m) :
    |value s t r a F| ≤ b * budget L t m * heat t (K L r) s s := by
  rw [value,← Real.norm_eq_abs,mul_assoc]
  have h := (summable_term s ht r a hF).norm
  have hs := (moment s ht r m).1.mul_left b
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum ?_ hs).trans ?_)
  · intro k
    rw [Real.norm_eq_abs]
    exact term_bound s ht r a hF k
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (moment s ht r m).2 hF.1

theorem grand (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool) (hF : Growth F b m) :
    HasSum (layer L t r a F) (∑ s : State L, value s t r a F) :=
  hasSum_sum (f := fun s : State L => term s t r a F)
    (fun s _ => (summable_term s ht r a hF).hasSum)

theorem bad_error (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool) (hF : Growth F b m) :
    |average L t r a F - regular L t r a F| ≤ b * budget L t m * badWeight L t r := by
  rw [average,(grand L ht r a hF).tsum_eq,regular,badWeight,
    ← sub_div,abs_div,abs_of_pos (Z_pos _ _ ht),← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Z_pos _ _ ht).le
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  by_cases hw : penalty s = 0
  · simp [hw]
  simpa only [ite_eq_right hw,sub_zero] using value_bound s ht r a hF

theorem budget_limit (hr : 1/2 < r) (hr' : r < 2/3) (m n : ℕ) :
    Tendsto (fun L : ℕ => (period L:ℝ)^n * (budget L (beta L) m * badWeight L (beta L) r))
      atTop (𝓝 0) := by
  have h := ((bad_rare hr hr' (n+5*m)).const_mul ((Real.exp 3*24)^m)).add
    ((bad_rare hr hr' n).const_mul ((m.factorial:ℝ) * (1 - Real.exp (-1))⁻¹))
  simp only [mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun L => ?_)
  dsimp [budget,boundTime,beta,shift,volume]
  push_cast
  rw [pow_add,pow_mul]
  ring

theorem good_enough {F : ℕ → Statistic} (a : Bool) (hr : 1/2 < r) (hr' : r < 2/3)
    (hF : ∀ L, Growth (F L) b m) (n : ℕ) :
    Tendsto (fun L => (period L:ℝ)^n *
      (average L (beta L) r a (F L) - regular L (beta L) r a (F L))) atTop (𝓝 0) := by
  have h := (budget_limit hr hr' m n).const_mul b
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards with L
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (period L:ℝ)^n by positivity)]
  exact (mul_le_mul_of_nonneg_left (bad_error L (beta_pos _).le r a (hF L))
    (pow_nonneg (Nat.cast_nonneg (period L)) n)).trans_eq (by ring)

theorem single_growth (L : ℕ) (u : ℝ) : Growth (single L u) 1 2 :=
  ⟨by norm_num,fun _ π d => by rw [one_mul]; exact single_bound L π d u⟩

theorem cross_growth (L : ℕ) (u v : ℝ) : Growth (cross L u v) 1 2 :=
  ⟨by norm_num,fun _ π d => by rw [one_mul]; exact cross_bound L π d u v⟩

end Cycles.Path
