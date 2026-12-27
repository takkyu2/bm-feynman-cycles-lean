module

public import Cycles.Absolute
public import Cycles.Series

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Filling

open Cycles.Path Real Matrix
variable {L : ℕ} {r z ε : ℝ}

def size (L : ℕ) : ℝ := beta L * volume L
def x (s : State L) := (number s:ℝ) / volume L
def weight (r : ℝ) (s : State L) := heat (beta L) (K L r) s s / Z L (beta L) r

theorem large (L : ℕ) : 0 < size L := mul_pos (beta_pos L) (Nat.cast_pos.mpr (vol_pos L))

theorem weight_pos (r : ℝ) (s : State L) : 0 < weight r s :=
  div_pos (heat_pos _ (beta_pos _).le r) (Z_pos _ r (beta_pos _).le)

theorem weight_total (L : ℕ) (r : ℝ) : ∑ s : State L, weight r s = 1 := by
  simp only [weight,← sum_div];exact div_self (Z_pos L r (beta_pos L).le).ne'

theorem as_average (L : ℕ) (r : ℝ) (a : Bool) (f : ℕ → ℝ) :
    average L (beta L) r a (fun n _ _ => f n) = ∑ s : State L, weight r s * f (number s) := by
  have he (s : State L) :
      HasSum (fun k => coeff s (beta L) r k * slice s (number s) a (fun n _ _ => f n) k)
        (heat (beta L) (K L r) s s * f (number s)) := by
    refine ((slice_sum (s:=s) rfl (beta L) r a).mul_right (f (number s))).congr_fun fun k => ?_
    simp only [Path.slice,mul_one,mul_assoc,div_mul_eq_mul_div,Finset.sum_mul]
  have hh : HasSum (layer L (beta L) r a (fun n _ _ => f n))
      (∑ s : State L, heat (beta L) (K L r) s s * f (number s)) :=
    hasSum_sum (f:=fun s k => coeff s (beta L) r k * slice s (number s) a (fun n _ _ => f n) k)
      (fun s _ => he s)
  rw [average,hh.tsum_eq,Finset.sum_div]
  exact sum_congr rfl fun s _ => by rw [weight,div_mul_eq_mul_div]

theorem tilt (s : State L) (r z : ℝ) :
    heat (beta L) (K L (r+z)) s s =
      exp (beta L * z * number s) * heat (beta L) (K L r) s s := by
  refine (heat_sum s s (beta L) (r+z)).unique
    (((heat_sum s s (beta L) r).mul_left _).congr_fun fun k => ?_)
  simp only [coeff,← mul_assoc,← exp_add]
  rw [show -(beta L)*(bare s (r+z)+shift L) =
    beta L*z*number s + -(beta L)*(bare s r+shift L) by unfold bare;ring]

theorem weight_tilt (s : State L) (r z : ℝ) :
    weight r s * exp (size L * (z*x s - (pressure L (r+z)-pressure L r))) = weight (r+z) s := by
  have h₁ := Z_pos L r (beta_pos L).le
  have h₂ := Z_pos L (r+z) (beta_pos L).le
  have hb := beta_pos L
  have hv : (0:ℝ) < volume L := Nat.cast_pos.mpr (vol_pos L)
  have he : size L * (z*x s - (pressure L (r+z)-pressure L r)) =
      beta L*z*number s + log (Z L (beta L) r) - log (Z L (beta L) (r+z)) := by
    unfold size x pressure
    field_simp;ring
  rw [he,exp_sub,exp_add,exp_log h₁,exp_log h₂,weight,weight,tilt]
  field_simp

theorem one_side (s : State L) {d y : ℝ}
    (hp : pressure L (r+z)-pressure L r ≤ z*d+y) :
    weight r s * (size L * (z * (x s-d))) ≤ weight r s * (size L * y) + weight (r+z) s := by
  have hu := weight_pos r s
  have ha : weight r s * (size L * (z*x s - (pressure L (r+z)-pressure L r))) ≤
      weight (r+z) s := by
    rw [← weight_tilt s r z]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _)) hu.le
  linarith only [ha,mul_le_mul_of_nonneg_left hp (mul_pos hu (large L)).le]

theorem slopes (hr : 1/2 < r) (hr' : r < 2/3) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ L in atTop,
      pressure L (r+d) - pressure L r ≤ d * density r + d*ε ∧
      pressure L (r+ -d) - pressure L r ≤ -d * density r + d*ε := by
  have h1 : r < 1 := by linarith
  let f (z : ℝ) := z / ((1-r)^2*(1-r-z))
  have hc : ContinuousAt f 0 := by
    have hp : 0 < 1-r := by linarith
    exact continuousAt_id.div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      (show (1-r)^2*(1-r-0) ≠ 0 by rw [sub_zero];positivity)
  obtain ⟨u,hu,hf⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨d,hd,hd'⟩ := exists_between (show 0 < min u (min (r-1/2) (2/3-r)) from
    lt_min hu (lt_min (by linarith) (by linarith)))
  obtain ⟨hdu,hd₁,hd₂⟩ := (lt_min_iff.mp hd').imp_right lt_min_iff.mp
  have hlim (z : ℝ) (hz : |z| = d) :
      ∀ᶠ L in atTop, pressure L (r+z)-pressure L r ≤ z*density r+d*ε := by
    have hab := abs_le.mp hz.le
    have ha : 1/2 < r+z := by linarith
    have hb : r+z < 2/3 := by linarith
    have h : |f z| < ε := by
      have h := hf (x:=z) (by rw [Real.dist_eq,sub_zero,hz];exact hdu)
      simpa only [Real.dist_eq,show f 0 = 0 by simp [f],sub_zero] using h
    apply ((absolute_pressure ha hb).sub (absolute_pressure hr hr')).eventually_le_const
    have he : pInf (r+z) - pInf r - z * density r = z*f z := by
      rw [pInf,pInf,show 32/Real.pi - bottom (r+z) - (32/Real.pi - bottom r) -
          z*density r = -bottom (r+z)+bottom r-density r*z by ring,
        centered_exact r z h1 (by linarith)]
      unfold f;ring
    have hs := lt_of_le_of_lt (le_abs_self (z*f z)) (by
      rw [abs_mul,hz];exact mul_lt_mul_of_pos_left h hd : |z*f z| < d*ε)
    linarith only [hs,he]
  exact ⟨d,hd,(hlim d (abs_of_pos hd)).and
    (hlim (-d) (by rw [abs_neg,abs_of_pos hd]))⟩

theorem deviation {d : ℝ} (hd : 0 < d) (a : Bool)
    (hp : pressure L (r+d) - pressure L r ≤ d * density r + d*ε ∧
      pressure L (r+ -d) - pressure L r ≤ -d * density r + d*ε) :
    |average L (beta L) r a (fun n _ _ => |(n:ℝ)/volume L - density r|)| ≤
      ε + 2/(size L*d) := by
  have hi (s : State L) : (weight r s * |x s-density r|) * (size L*d) ≤
      weight r s * (size L * (d*ε)) + weight (r+d) s + weight (r+ -d) s := by
    rcases le_total (density r) (x s) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [one_side s hp.1, weight_pos (r+ -d) s]
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [one_side s hp.2, weight_pos (r+d) s]
  rw [as_average,abs_of_nonneg (sum_nonneg fun s _ => mul_nonneg
    (weight_pos _ _).le (abs_nonneg _)),← sub_le_iff_le_add',le_div_iff₀ (mul_pos (large L) hd)]
  have hs := sum_le_sum (s:=univ) fun s _ => hi s
  simp only [sum_add_distrib,← Finset.sum_mul,weight_total,one_mul] at hs
  unfold x at hs
  linarith only [hs]

theorem size_top : Tendsto size atTop atTop := by
  refine tendsto_atTop_mono (fun L => ?_) beta_top
  exact le_mul_of_one_le_right (beta_pos _).le (show (1:ℝ) ≤ volume L by exact_mod_cast vol_pos L)

end Cycles.Filling

namespace Cycles

theorem number_law {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    Tendsto (fun L => Path.average L (beta L) r a
      (fun n _ _ => |(n:ℝ)/volume L - density r|)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,h⟩ := Filling.slopes hr hr' (half_pos hε)
  have ht := (Filling.size_top.atTop_mul_const hd).const_div_atTop (2:ℝ)
  filter_upwards [h,ht.eventually_lt_const (half_pos hε)] with L hL hsmall
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (Filling.deviation hd a hL) (by linarith only [hsmall])

end Cycles
