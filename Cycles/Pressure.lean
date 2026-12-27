module

public import Cycles.Weight

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

variable {L : ℕ} {r : ℝ}

theorem period_top : Tendsto (fun L : ℕ => (period L:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => Nat.cast_le (α:=ℝ) |>.mpr
    (show n ≤ period n by unfold period;omega)) tendsto_natCast_atTop_atTop

theorem vol_top : Tendsto (fun L : ℕ => (volume L:ℝ)) atTop atTop := by
  simpa [volume,Function.comp_def] using (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp period_top

theorem beta_top : Tendsto beta atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp period_top

theorem eventual_tail :
    ∀ᶠ L : ℕ in atTop, (cellDim:ℝ)^(volume L) * Real.exp (-51 * beta L) ≤
      Real.exp (-(period L:ℝ)) := by
  filter_upwards [period_top.eventually (eventually_ge_atTop (Real.log cellDim))] with L hL
  have hp : 1 ≤ (period L:ℝ) := by exact_mod_cast period_pos L
  have hc : (0:ℝ) < cellDim := Nat.cast_pos.mpr cell_pos
  rw [← Real.exp_log (pow_pos hc (volume L)),← Real.exp_add,Real.log_pow,Real.exp_le_exp]
  simp only [volume, Nat.cast_pow,beta]
  have he := mul_le_mul_of_nonneg_left hL (sq_nonneg (period L:ℝ))
  nlinarith only [he,mul_le_mul_of_nonneg_left (one_le_pow₀ hp (n:=2)) (show 0 ≤ (period L:ℝ) by linarith),
    hp]

theorem bad_rare {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (m : ℕ) :
    Tendsto (fun L : ℕ => (period L:ℝ)^m * badWeight L (beta L) r) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun L =>
    mul_nonneg (by positivity) (bad_bound L (beta_pos L).le hr hr').1) ?_
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp period_top)
  filter_upwards [eventual_tail] with L hL
  exact mul_le_mul_of_nonneg_left ((bad_bound L (beta_pos L).le hr hr').2.trans hL)
    (by positivity)

theorem squeeze_pressure (L : ℕ) (hr : 1/2 < r) (hr' : r < 2/3) :
    -bottom r - 1/(volume L:ℝ) ≤ pressure L r - spinPressure L ∧
    pressure L r - spinPressure L ≤ -bottom r + Real.log cellDim / beta L := by
  have hb := beta_pos L
  have hv : 0 < (volume L:ℝ) := Nat.cast_pos.mpr (vol_pos _)
  obtain ⟨h₁,h₂⟩ := log_cell_bound L hb.le hr hr'
  unfold pressure spinPressure
  rw [← sub_div]
  constructor
  · rw [le_div_iff₀ (mul_pos hb hv)]
    field_simp
    linarith only [h₁]
  rw [div_le_iff₀ (mul_pos hb hv)]
  field_simp
  linarith only [h₂]

theorem relative_pressure {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r - spinPressure L) atTop (𝓝 (-bottom r)) := by
  have h₁ := (vol_top.const_div_atTop (1:ℝ)).const_sub (-bottom r)
  have h₂ := (beta_top.const_div_atTop (Real.log cellDim)).const_add (-bottom r)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
    (fun L => (squeeze_pressure L hr hr').1) (fun L => (squeeze_pressure L hr hr').2)

theorem pressure_differences {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r - pressure L mu) atTop (𝓝 (-bottom r + bottom mu)) := by
  have h := (relative_pressure hr hr').sub (relative_pressure
    (by norm_num [mu] : 1/2 < mu) (by norm_num [mu] : mu < 2/3))
  simpa only [sub_sub_sub_cancel_right,sub_neg_eq_add] using h

theorem derivative_near {r : ℝ} (hr : r < 1) :
    HasDerivAt (fun x => -bottom x) (density r) r := by
  have hn : 1-r ≠ 0 := by linarith
  have h := ((hasDerivAt_id' r).const_mul (-4) |>.sub
    (((hasDerivAt_id' r).pow 2).div ((hasDerivAt_id' r).const_sub 1) hn)).neg
  convert h using 1
  · rfl
  unfold density
  norm_num
  field_simp
  ring

theorem density_mu : density mu = 37/4 := by norm_num [density,mu]

theorem centered_exact (r z : ℝ) (hr : r < 1) (hz : r+z < 1) :
    -bottom (r+z) + bottom r - density r * z = z^2/((1-r)^2*(1-r-z)) := by
  have h₁ : 1-r ≠ 0 := by linarith
  have h₂ : 1-r-z ≠ 0 := by linarith
  unfold bottom density
  rw [← sub_sub]
  field_simp
  ring

theorem both_sides {r : ℝ} (hr : r < 1) :
    Tendsto (fun z => 2*(-bottom (r+z)+bottom r-density r*z)/z^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (2/(1-r)^3)) := by
  have hn : (1-r)^2*(1-r-(0:ℝ)) ≠ 0 := by
    have : 0 < 1-r := by linarith
    rw [sub_zero];positivity
  have h₀ : ContinuousAt (fun z : ℝ => 2/((1-r)^2*(1-r-z))) 0 := by
    exact continuousAt_const.div (continuousAt_const.mul
      (continuousAt_const.sub continuousAt_id)) hn
  have he := h₀.continuousWithinAt (s := {0}ᶜ)
  rw [ContinuousWithinAt,sub_zero,← pow_succ] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1-r by linarith))] with z hz hz'
  have nz : z ≠ 0 := hz
  have hz₁ : z < 1-r := hz'
  rw [centered_exact _ _ hr (by linarith)]
  field_simp

theorem bm1_response :
    HasDerivAt (fun x => -bottom x) (37/4) mu ∧
    Tendsto (fun z => 2*(-bottom (mu+z)+bottom mu-37/4*z)/z^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (125/4)) := by
  rw [← density_mu,show (125:ℝ)/4 = 2/(1-mu)^3 by norm_num [mu]]
  exact ⟨derivative_near (by norm_num [mu]),both_sides (by norm_num [mu])⟩

end Cycles
