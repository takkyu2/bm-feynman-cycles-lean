module

public import Cycles.Dynamic
public import Cycles.Absolute
public import Cycles.Selection
public import Cycles.Thermal
public import Cycles.WindingLaw
public import Cycles.Paths

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Rank

theorem coexistence (a : Bool) :
    (∀ r : ℝ, 1/2 < r → r < 2/3 → Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r))) ∧
    (HasDerivAt pInf (37/4) mu ∧ HasDerivAt (deriv pInf) (125/4) mu) ∧
    (∀ (L : ℕ) (t : ℝ) (D E : Set (Site L)) (k : ℤ) (O P : Op L),
      LocalCharge D k O → LocalCharge E (-k) P → k ≠ 0 → Disjoint (halo D) (halo E) →
      expect t mu (O * P) = 0) ∧
    (∀ (L : ℕ) (t : ℝ), 0 ≤ t → ∀ u : Site L → ℂ,
      (∑ i, ‖u i‖^2) = 1 → ‖mode L t mu u‖ ≤ 21) ∧
    (∀ (L : ℕ) (t : ℝ), helicity L t mu a = 0) ∧
    (∀ ν : ℝ, 0 < ν →
      Tendsto (fun L => Probe.finite L (beta L) mu a ν) atTop (𝓝 (Probe.F mu a ν))) ∧
    (Tendsto (Probe.F mu a) (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Probe.Drude mu a = 0 ∧
      ∃ c C : ℝ, 0 < c ∧
        (∀ ν : ℝ, 0 < ν → ν ≤ 1 → c ≤ Probe.F mu a ν/ν ∧ Probe.F mu a ν/ν ≤ C) ∧
        c ≤ liminf (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ∧
        liminf (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ≤
          limsup (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ∧
        limsup (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ≤ C) ∧
    (∀ x : ℝ, 0 < x → x < 1 →
      Tendsto (fun L => Path.average L (beta L) mu a (fun _ p _ => fraction p x))
        atTop (𝓝 (1-x))) ∧
    (∀ f : BoundedContinuousFunction Masses ℝ,
      Tendsto (fun L => Path.average L (beta L) mu a
        (fun n p _ => f (fractions n (profile p)))) atTop (𝓝 (PDmean f))) ∧
    (∀ (L N k : ℕ) (x : Path.Named L N) (π : Perm N) (w : Path.Trail L N k),
      Path.closed x π w ≠ 0 → (∑ C ∈ cycles π, Path.wind L (Path.travel a x w) C) = 0) ∧
    (∀ (L : ℕ) (t : ℝ), 0 ≤ t → Path.I L t mu a 0 + Path.J L t mu a 0 0 = 0) ∧
    0 < liminf (fun L => Path.I L (beta L) mu a (1/4) / beta L) atTop ∧
    (∀ᶠ L in atTop, 0 < Path.I L (beta L) mu a 0) ∧
    Tendsto (fun L => -Path.J L (beta L) mu a (1/4) (1/4) / Path.I L (beta L) mu a 0)
      atTop (𝓝 (1/4)) ∧
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      Path.average L (beta L) mu a (Path.opposed L (1/4) c)) atTop := by
  have hr : 1/2 < mu := by norm_num [mu]
  have hr' : mu < 2/3 := by norm_num [mu]
  refine ⟨fun _ h h' => absolute_pressure h h', pressure_at_mu,
    fun _ t _ _ _ _ _ => local_selection t mu,
    fun _ _ ht => mode_bound ht mu, fun L t => static_zero L t mu a,
    fun ν hν => (optical_limit hr hr' a hν).1, bm34 hr hr' a,
    fun _ h h' => thermal_fraction hr hr' a h.le h'.le,thermal_ranks hr hr' a,
    fun _ _ _ x π w hw => (winding_path a x π w hw).2,
    fun L _ ht => (winding_trace L ht mu a 0 0).2.2,
    winding_growth hr hr' a (by norm_num) (by norm_num), ?_, ?_,
    opposite_winding hr hr' a (by norm_num) (by norm_num)⟩
  · filter_upwards [Mark.denominator hr hr' a] with L hL
    exact pos_of_mul_pos_left (by
      rw [← div_eq_mul_inv]
      exact lt_of_lt_of_le (by norm_num) hL) (inv_nonneg.mpr (beta_pos L).le)
  simpa only [show (max 0 (1-(1:ℝ)/4-1/4))^2 = 1/4 by norm_num] using
    winding_ratio hr hr' a (x:=1/4) (y:=1/4) (by norm_num) (by norm_num)

end Cycles
