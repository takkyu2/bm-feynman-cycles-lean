module

public import Cycles.Excess

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

open Spin Mark Optic
variable {w w' : Labels L} {u v : Word L → ℝ}

theorem projected (hp : Valid r p) (t : ℝ) (a : Bool) (f : ℝ → ℝ) (h₀ : f 0 = 0) :
    total L t r * sample L f =
      2/(volume L:ℝ) * ∑ j, ∑ w ∈ eligible L, ((dipole L a *ᵥ p.1.col j) ⬝ᵥ lifted w)^2 *
        (gibbs L t r (resting w r) * f (p.2 j-resting w r)) := by
  rw [total,Finset.sum_mul,sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← line_value hp a w f h₀,mul_left_comm (share _ _ _)]
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_left_comm];rfl

theorem transfer (hp : Valid r p) (ht : 0 ≤ t) (a : Bool)
    (f : ℝ → ℝ) (h₀ : f 0 = 0) (hf : ∀ x, |f x| ≤ 1) :
    |value p t r a f - total L t r * sample L f| ≤ 2 * volume L * (1-total L t r) := by
  have hv : 0 < (volume L:ℝ) := by exact_mod_cast vol_pos L
  rw [swap_axes,projected hp t a f h₀,← mul_sub,← sum_sub_distrib,abs_mul,
    abs_of_pos (div_pos (by norm_num) hv)]
  refine le_trans (b:=2/(volume L:ℝ)*((volume L:ℝ)^2 * (1-total L t r)))
    (mul_le_mul_of_nonneg_left ?_
    (div_pos (by norm_num : (0:ℝ)<2) hv).le) ?_
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (excess_bound hp ht a))
    exact fun j _ => excess_abs hp ht (dipole L a *ᵥ p.1.col j) f hf (p.2 j)
  exact le_of_eq (by field_simp)

theorem residual (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (ν : ℝ) :
    Rapid (fun L => value (chosen L r) (beta L) r a (fun x => peak (ν⁻¹*x)) -
      total L (beta L) r * reference L ν) := by
  refine (((total_rapid hr hr').neg.poly 2).const_mul 2).limit ?_
  filter_upwards with L
  refine (transfer (valid L r) (beta_pos L).le a (fun x => peak (ν⁻¹*x))
    (by simp [peak]) (fun x => peak_abs _)).trans (le_of_eq ?_)
  rw [volume,Nat.cast_pow];ring

theorem at_frequency (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (hν : 0 < ν) :
    Tendsto (fun L => finite L (beta L) r a ν) atTop (𝓝 (ν * Optic.response ν)) := by
  have he := (residual hr hr' a ν).tendsto.add ((total_limit hr hr').mul (reference_limit hν))
  simp only [sub_add_cancel,one_mul,zero_add] at he
  simp only [finite,kubo_scaled (valid _ _) _ _ hν]
  exact he.const_mul _

theorem F_eq (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (hν : 0 < ν) :
    F r a ν = ν * Optic.response ν := (at_frequency hr hr' a hν).limUnder_eq

theorem optical_bounds (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 → c ≤ F r a ν/ν ∧ F r a ν/ν ≤ Optic.upper := by
  obtain ⟨c,hc,h⟩ := window
  refine ⟨c,hc,fun ν hν hν' => ?_⟩
  rw [F_eq hr hr' a hν,mul_div_cancel_left₀ _ hν.ne']
  exact h ν hν hν'

end Cycles.Probe
