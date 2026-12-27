module

public import Cycles.Sampling
public import Cycles.Thermal
public import Cycles.WindingLaw

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Rank MeasureTheory

theorem history_measure (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    IsProbabilityMeasure (Path.law L t r) ∧
    ∀ (a : Bool) (F : Path.Statistic) (b : ℝ) (m : ℕ), 0 ≤ b →
      (∀ n π d, |F n π d| ≤ b * (∑ i, |(d i:ℝ)|)^m) →
      Integrable (Path.observe a F) (Path.law L t r) ∧
      (∫ h, Path.observe a F h ∂(Path.law L t r)) = Path.average L t r a F := by
  exact ⟨Path.normalized_law L ht r,fun a F b m hb hF =>
    Path.law_integral L ht r a (F:=F) (b:=b) (m:=m) ⟨hb,hF⟩⟩

theorem pd_convergence {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    (∀ u, Tendsto (fun k => gem k u) atTop (𝓝 (pd u))) ∧
    (∀ᵐ u ∂uniforms, ‖pd u‖ = 1 ∧ (∀ i, 0 ≤ pd u i) ∧ Antitone (fun i => pd u i)) ∧
    ∃ (P : ℕ → ProbabilityMeasure Masses) (Q : ProbabilityMeasure Masses),
      (∀ L, (P L : Measure Masses) = (Path.law L (beta L) r).map Path.masses) ∧
      (Q : Measure Masses) = uniforms.map pd ∧ Tendsto P atTop (𝓝 Q) := by
  have hprob (L : ℕ) : IsProbabilityMeasure ((Path.law L (beta L) r).map Path.masses) := by
    have := Path.normalized_law L (beta_pos L).le r
    constructor
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,measure_univ]
  let P := fun L : ℕ =>
    (⟨(Path.law L (beta L) r).map Path.masses,hprob L⟩ : ProbabilityMeasure Masses)
  refine ⟨gem_limit,pd_normalized.mono fun u hu => ⟨hu,pd_order u⟩,P,target,
    fun _ => rfl,rfl,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro f
  have he : (∫ x, f x ∂(target : Measure Masses)) = PDmean f :=
    integral_map pd_measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [he]
  refine (thermal_ranks hr hr' false f).congr' (Eventually.of_forall fun L => ?_)
  change _ = ∫ x, f x ∂((Path.law L (beta L) r).map Path.masses)
  rw [integral_map Measurable.of_discrete.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  exact (Path.law_integral L (beta_pos L).le r false
    (F:=fun n p _ => f (fractions n (profile p))) (b:=‖f‖) (m:=0)
    ⟨norm_nonneg _,fun n p _ => by
      rw [pow_zero,mul_one,← Real.norm_eq_abs];exact f.norm_coe_le_norm _⟩).2.symm

theorem winding_event {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      (Path.law L (beta L) r).real {h | Path.observe a (Path.opposed L (1/4) c) h = 1}) atTop := by
  obtain ⟨c,hc,h⟩ := opposite_winding hr hr' a (x:=1/4) (by norm_num) (by norm_num)
  refine ⟨c,hc,?_⟩
  have he (L : ℕ) :
      (Path.law L (beta L) r).real {h | Path.observe a (Path.opposed L (1/4) c) h = 1} =
      Path.average L (beta L) r a (Path.opposed L (1/4) c) := by
    rw [← integral_indicator_one (by exact MeasurableSet.of_discrete),
      ← (Path.law_integral L (beta_pos L).le r a (Mark.event_growth L (1/4) c)).2]
    congr 1
    funext w
    simp only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,Path.observe,Path.opposed]
    split <;> simp_all only [ite_true,ite_false,zero_ne_one]
  simpa only [he] using h

end Cycles
