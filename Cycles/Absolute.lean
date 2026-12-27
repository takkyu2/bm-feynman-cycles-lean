module

public import Cycles.SpinLow

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Matrix Spin

theorem spin_density (L : ℕ) :
    -(spinFloor L)/(volume L) = (32 / Real.pi) /
      Real.sinc ((Real.pi/2) / period L) := by
  have hp : 0 < (period L:ℝ) := Nat.cast_pos.mpr (period_pos _)
  have hh : 0 < Real.pi / 2 / period L := by positivity
  have hh' : Real.pi/2 / period L < Real.pi := by
    have ht := div_le_self (a:=Real.pi/2) (by positivity)
      (show (1:ℝ) ≤ period L by exact_mod_cast period_pos L)
    linarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hh hh'
  rw [spinFloor,volume,Nat.cast_pow,Real.sinc_of_ne_zero hh.ne',show Real.pi/(2*(period L:ℝ)) = Real.pi/2/period L by ring]
  field_simp
  ring

theorem spin_absolute :
    Tendsto spinPressure atTop (𝓝 (32 / Real.pi)) := by
  have hs := (Real.continuous_sinc.tendsto 0).comp (period_top.const_div_atTop (Real.pi/2))
  rw [Real.sinc_zero] at hs
  have hd : Tendsto (fun L => -(spinFloor L)/(volume L)) atTop (𝓝 (32/Real.pi)) := by
    have hd := tendsto_const_nhds (x := 32/Real.pi) |>.div hs one_ne_zero
    rw [div_one] at hd
    simp only [spin_density]
    exact hd
  have hr := (spin_decay (a:=1) one_pos).tendsto.add_const 1
  simp only [one_mul,sub_add_cancel,zero_add] at hr
  have hl := ((hr.log one_ne_zero).div_atTop beta_top).div_atTop vol_top
  have he := hd.add hl
  rw [add_zero] at he
  refine he.congr' (Eventually.of_forall fun L => ?_)
  have hz := spinZ_pos L (beta_pos L).le
  have hb := beta_pos L
  have hv : 0 < (volume L:ℝ) := Nat.cast_pos.mpr (vol_pos L)
  simp only [spinPressure,spinRatio,Real.log_mul (Real.exp_pos _).ne' hz.ne',Real.log_exp]
  field_simp
  ring

theorem absolute_pressure {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r)) := by
  rw [pInf,sub_eq_add_neg]
  simpa only [add_sub_cancel] using spin_absolute.add (relative_pressure hr hr')

theorem differential {r : ℝ} (hr : r < 1) : HasDerivAt pInf (density r) r := by
  change HasDerivAt (fun x => 32/Real.pi - bottom x) (density r) r
  simp only [sub_eq_add_neg]
  exact (derivative_near hr).const_add (32/Real.pi)

theorem curvature {r : ℝ} (hr : r < 1) :
    HasDerivAt (deriv pInf) (2/(1-r)^3) r := by
  have hh : 1-r ≠ 0 := by linarith
  have h : HasDerivAt density (2/(1-r)^3) r := by
    convert (((((hasDerivAt_id' r).const_sub 1).inv hh).pow 2).const_add 3) using 1
    · rfl
    norm_num
    field_simp
  exact h.congr_of_eventuallyEq ((gt_mem_nhds hr).mono fun _ hx => (differential hx).deriv)

theorem pressure_at_mu :
    HasDerivAt pInf (37/4) mu ∧ HasDerivAt (deriv pInf) (125/4) mu := by
  rw [← density_mu,show (125:ℝ)/4 = 2/(1-mu)^3 by norm_num [mu]]
  exact ⟨differential (by norm_num [mu]),curvature (by norm_num [mu])⟩

end Cycles
