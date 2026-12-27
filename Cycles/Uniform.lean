module

public import Cycles.Sticks

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Rank

open MeasureTheory

/- Adapted from takkyu2/dilute-bh-permutation-lean (Apache-2.0). Only normalized finite
mixtures are needed. No assumptions on the gas enter here. -/
/-- The fallback is immaterial for limits with eventually physical parameters. -/
def asProb {X : Type} [MeasurableSpace X] [Nonempty X] (μ : Measure X) :
    ProbabilityMeasure X :=
  if h : IsProbabilityMeasure μ then @Measure.toProbabilityMeasure X _ μ h else (Measure.dirac (Classical.arbitrary X)).toProbabilityMeasure

def mixture {X ι : Type} [MeasurableSpace X] [Nonempty X]
    (p : ι → ℝ) (Y : ι → Draws → X) : ProbabilityMeasure X :=
  asProb (Measure.sum fun i => ENNReal.ofReal (p i) • uniforms.map (Y i))

theorem mixture_eq {X ι : Type} [MeasurableSpace X] [Nonempty X]
    {p : ι → ℝ} {Y : ι → Draws → X} (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (hy : ∀ i, Measurable (Y i)) :
    (mixture p Y : Measure X) = Measure.sum fun i => ENNReal.ofReal (p i) • uniforms.map (Y i) := by
  have h : IsProbabilityMeasure
      (Measure.sum fun i => ENNReal.ofReal (p i) • uniforms.map (Y i)) := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply,smul_eq_mul,Measure.map_apply (hy _) MeasurableSet.univ,
      Set.preimage_univ,measure_univ,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable,hs.tsum_eq,ENNReal.ofReal_one]
  unfold mixture asProb
  split
  · rfl
  contradiction

theorem mixture_integral {X ι : Type} [MeasurableSpace X] [Nonempty X]
    {p : ι → ℝ} {Y : ι → Draws → X} (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (hy : ∀ i, Measurable (Y i))
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (mixture p Y)) :
    HasSum (fun i => p i * ∫ u, f (Y i u) ∂uniforms)
      (∫ x, f x ∂(mixture p Y : Measure X)) := by
  rw [mixture_eq hp hs hy] at hi ⊢
  apply (hasSum_integral_measure hi).congr_fun
  intro i
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hp i),smul_eq_mul,
    integral_map (hy i).aemeasurable hf.aestronglyMeasurable]


def mean (N : ℕ) (f : Perm N → ℝ) := (∑ π, f π) / order N

def allRanks (N : ℕ) : ProbabilityMeasure Masses :=
  mixture (fun _ : Perm N => (order N)⁻¹) (fun π _ => fractions N (profile π))

def target : ProbabilityMeasure Masses :=
  ⟨uniforms.map pd, ⟨by rw [Measure.map_apply pd_measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

theorem mean_eq (N : ℕ) (f : Shape → ℝ) :
    mean N (fun π => f (profile π)) = E N f := by
  rw [mean,profile_sum_eq,mul_div_cancel_left₀ _ (order_pos _).ne']

theorem integral_allRanks (N : ℕ) {f : Masses → ℝ} (hf : Measurable f)
    (hi : Integrable f (allRanks N)) :
    (∫ x, f x ∂(allRanks N : Measure Masses)) =
      mean N (fun π => f (fractions N (profile π))) := by
  have hs : HasSum (fun _ : Perm N => (order N)⁻¹) 1 := by
    have he : ∑ _ : Perm N, (order N)⁻¹ = 1 := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ (order_pos N).ne'
    exact he ▸ hasSum_fintype _
  have h := mixture_integral (fun _ => (inv_pos.mpr (order_pos N)).le) hs
    (Y := fun π _ => fractions N (profile π)) (fun _ => measurable_const) hf hi
  simpa [allRanks,mean,div_eq_inv_mul,Finset.mul_sum] using h.tsum_eq.symm

theorem convergeRanks : Tendsto allRanks atTop (𝓝 target) := by
  apply unit_criterion
  intro f C hc hu hn hl
  have ht : UnitTest f C := ⟨hn,fun x => (hu x).1,fun x => (hu x).2,hl⟩
  have he : (∫ x, f x ∂(target : Measure Masses)) = PDmean f :=
    integral_map pd_measurable.aemeasurable hc.measurable.aestronglyMeasurable
  rw [he]
  refine ht.uniform_limit.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [integral_allRanks n hc.measurable (int_unit hc hu _),← mean_eq]

end Cycles.Rank

namespace Cycles
open Rank MeasureTheory

theorem uniform_ranks (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun n : ℕ => (∑ π : Perm n, f (fractions n (profile π))) /
      (n.factorial : ℝ)) atTop (𝓝 (PDmean f)) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp convergeRanks f
  have he : (∫ x, f x ∂(target : Measure Masses)) = PDmean f :=
    integral_map pd_measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [integral_allRanks n f.continuous.measurable (f.integrable _),mean,order_eq]

end Cycles
