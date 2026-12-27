module

public import Cycles.Outcome
public import Cycles.Average

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank MeasureTheory
variable {L m : ℕ} {t r b : ℝ} {F : Statistic}

set_option synthInstance.maxSize 512

instance (L : ℕ) : Countable (History L) := by unfold History; infer_instance

instance (L : ℕ) : DiscreteMeasurableSpace (History L) := ⟨fun _ => trivial⟩

theorem chance_nn (ht : 0 ≤ t) (r : ℝ) (h : History L) : 0 ≤ chance t r h :=
  div_nonneg (div_nonneg (mul_nonneg (coeff_nonneg _ ht _ _) (closed_nonneg _ _ _))
    (Nat.cast_nonneg _)) (Z_pos _ _ ht).le

theorem unfold_layer (L : ℕ) (t r : ℝ) (a : Bool) (F : Statistic) (k : ℕ) :
    (∑' x : Layer L k, chance t r (show History L from ⟨k,x⟩) * observe a F ⟨k,x⟩) =
      layer L t r a F k / Z L t r := by
  rw [tsum_fintype,Fintype.sum_sigma,layer,Finset.sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type,slice]
  simp only [Fintype.sum_prod_type,Finset.sum_div,Finset.mul_sum,chance,observe]
  exact sum_congr rfl fun π _ => sum_congr rfl fun X _ =>
    sum_congr rfl fun w _ => by ring

theorem law_summable (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool)
    (hF : Growth F b m) (hn : ∀ N π d, 0 ≤ F N π d) :
    Summable (fun h : History L => chance t r h * observe a F h) := by
  apply (summable_sigma_of_nonneg (f:=fun h : Σ k, Layer L k =>
    chance t r (show History L from h) * observe a F h)
    (fun h => mul_nonneg (chance_nn ht _ _) (hn _ _ _))).mpr
  refine ⟨fun k => (hasSum_fintype _).summable,?_⟩
  simp_rw [unfold_layer]
  exact ((grand L ht r a hF).div_const (Z L t r)).summable

theorem law_abs (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool) (hF : Growth F b m) :
    Summable (fun h : History L => chance t r h * ‖observe a F h‖) := by
  simp only [Real.norm_eq_abs]
  exact law_summable L ht r a (F:=fun n π d => |F n π d|)
    (b:=b) (m:=m) ⟨hF.1,fun n π d => by rw [abs_abs];exact hF.2 _ _ _⟩
    (fun _ _ _ => abs_nonneg _)

theorem law_total (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool) (hF : Growth F b m) :
    HasSum (fun h : History L => chance t r h * observe a F h) (average L t r a F) := by
  have hs : Summable (fun h : Σ k, Layer L k =>
      chance t r (show History L from h) * observe a F h) := by
    refine Summable.of_norm ((law_abs L ht r a hF).congr fun h => ?_)
    rw [norm_mul,Real.norm_eq_abs (chance t r h),abs_of_nonneg (chance_nn ht r h)]
  have he := hs.hasSum
  rw [hs.tsum_sigma] at he
  simp_rw [unfold_layer] at he
  rw [tsum_div_const] at he
  exact he

theorem normalized_law (L : ℕ) (ht : 0 ≤ t) (r : ℝ) : IsProbabilityMeasure (law L t r) := by
  have hc : Growth (fun _ _ _ => 1) 1 0 := ⟨zero_le_one,by simp⟩
  have h : HasSum (chance (L:=L) t r) 1 := by
    have h := law_total L ht r false hc
    rw [normalized _ ht] at h
    simpa only [observe,mul_one] using h
  constructor
  rw [law,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (chance_nn ht r) h.summable,h.tsum_eq,ENNReal.ofReal_one]

theorem law_integral (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool) (hF : Growth F b m) :
    Integrable (observe a F) (law L t r) ∧
    (∫ h, observe a F h ∂(law L t r)) = average L t r a F := by
  have hi : Integrable (observe a F) (law L t r) := by
    refine integrable_sum_measure (fun h =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ?_
    simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (chance_nn ht _ _),
      smul_eq_mul]
    exact law_abs L ht r a hF
  refine ⟨hi,(hasSum_integral_measure hi).unique ?_⟩
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (chance_nn ht _ _),
    smul_eq_mul]
  exact law_total L ht r a hF

end Cycles.Path
