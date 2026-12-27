module

public import Cycles.Pool

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

variable {t r b : ℝ} {v u : Labels L → ℝ}

def total (L : ℕ) (t r : ℝ) := ∑ w ∈ eligible L, share w t r

theorem total_nn (L : ℕ) (ht : 0 ≤ t) (r : ℝ) : 0 ≤ total L t r :=
  sum_nonneg fun _ _ => (share_pos _ ht r).le

theorem pool_const (L : ℕ) (t r c : ℝ) :
    pool L t r (fun _ => c) = total L t r * c := by rw [pool,total,Finset.sum_mul]

theorem total_norm (L : ℕ) (ht : 0 ≤ t) (r : ℝ) :
    total L t r * spinRatio L t = 1 - badWeight L t r := by
  have hf : Growth (fun _ _ _ => 1) 1 0 := ⟨zero_le_one,by simp⟩
  have he (s : State L) : value s t r false (fun _ _ _ => 1) = heat t (K L r) s s :=
    (slice_sum rfl t r false).tsum_eq
  have hu := (regular_eq L ht r false hf).symm
  have hc (w : Labels L) : contribution w (pop w) t false (fun _ _ _ => 1) =
      spinRatio L t := by rw [const_contribution rfl,mul_one]
  simp only [hc,pool_const,regular,he] at hu
  rw [hu,badWeight,eq_sub_iff_add_eq,← add_div,← sum_add_distrib,div_eq_iff (Z_pos _ _ ht).ne',
    one_mul,Z,Matrix.trace]
  exact sum_congr rfl fun s _ => by split <;> simp

theorem bad_nn (L : ℕ) (ht : 0 ≤ t) (r : ℝ) : 0 ≤ badWeight L t r :=
  div_nonneg (sum_nonneg fun s _ => by split;exact le_rfl;exact (heat_pos s ht r).le)
    (Z_pos _ _ ht).le

theorem total_le (L : ℕ) (ht : 0 ≤ t) (r : ℝ) : total L t r ≤ 1 := by
  have h := le_mul_of_one_le_right (total_nn L ht r) (Spin.spin_lb L t)
  rw [total_norm _ ht r] at h
  exact h.trans (sub_le_self _ (bad_nn L ht r))

theorem total_rapid (hr : 1/2 < r) (hr' : r < 2/3) :
    Rapid (fun L => total L (beta L) r - 1) := by
  have h : Rapid (fun L => spinRatio L (beta L) - 1) := by
    simpa only [one_mul] using Spin.spin_decay one_pos
  refine ((Rapid.bad hr hr').add h).limit ?_
  filter_upwards with L
  have hu := total_le L (beta_pos L).le r
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith only [total_norm L (beta_pos L).le r,
    mul_le_of_le_one_left (sub_nonneg.mpr (Spin.spin_lb L (beta L))) hu]

theorem total_limit (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => total L (beta L) r) atTop (𝓝 1) := by
  simpa only [sub_add_cancel,zero_add] using (total_rapid hr hr').tendsto.add_const 1

theorem pool_mono (ht : 0 ≤ t) (r : ℝ) (h : ∀ w, u w ≤ v w) :
    pool L t r u ≤ pool L t r v :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h _) (share_pos w ht _).le

theorem pool_error (ht : 0 ≤ t) (r : ℝ) (hb : 0 ≤ b) (h : ∀ w, |u w - v w| ≤ b) :
    |pool L t r u - pool L t r v| ≤ b := by
  rw [pool,pool,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_of_le_one_left hb (total_le L ht r))
  rw [total,Finset.sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sub,abs_mul,abs_of_pos (share_pos _ ht _)]
  exact mul_le_mul_of_nonneg_left (h w) (share_pos _ ht _).le

theorem pop_ge (w : Labels L) : L ≤ pop w := by
  have h := Fits.bounds (show Fits w (pop w) from rfl)
  unfold volume period at h
  nlinarith [h.1]

theorem pool_limit (hr : 1/2 < r) (hr' : r < 2/3) {f : ℕ → ℝ} {x : ℝ}
    (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun L => pool L (beta L) r (fun w => f (pop w))) atTop (𝓝 x) := by
  have he : Tendsto (fun L => pool L (beta L) r (fun w => f (pop w)) -
      pool L (beta L) r (fun _ => x)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h _ (half_pos hε))
    filter_upwards [eventually_ge_atTop n] with L hL
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (pool_error (beta_pos L).le r (half_pos hε).le
      (fun w => by simpa only [Real.dist_eq] using
        (hn (pop w) (hL.trans (pop_ge w))).le)) (half_lt_self hε)
  simp only [pool_const] at he
  simpa only [sub_add_cancel,one_mul,zero_add] using he.add ((total_limit hr hr').mul_const x)

end Cycles.Mark
