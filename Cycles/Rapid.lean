module

public import Cycles.Pressure

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

def Rapid (f : ℕ → ℝ) := ∀ m : ℕ,
  Tendsto (fun L => (period L:ℝ)^m * f L) atTop (𝓝 0)

namespace Rapid
variable {f g : ℕ → ℝ}

theorem tendsto (h : Rapid f) : Tendsto f atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using h 0

theorem add (hf : Rapid f) (hg : Rapid g) : Rapid (fun i => f i + g i) := by
  intro m
  simpa only [mul_add,add_zero] using (hf m).add (hg m)

theorem const_mul (hf : Rapid f) (c : ℝ) : Rapid (fun i => c * f i) := by
  intro m
  simpa only [mul_left_comm c,mul_zero] using (hf m).const_mul c

theorem neg (hf : Rapid f) : Rapid (fun i => -f i) := by simpa using hf.const_mul (-1)

theorem times (hf : Rapid f) {c : ℝ} (hg : Tendsto g atTop (𝓝 c)) :
    Rapid (fun i => f i * g i) := by
  intro m
  simpa only [zero_mul,mul_assoc] using (hf m).mul hg

theorem mul (hf : Rapid f) (hg : Rapid g) : Rapid (fun i => f i * g i) :=
  hf.times hg.tendsto

theorem poly (hf : Rapid f) (n : ℕ) : Rapid (fun i => (period i:ℝ)^n * f i) := by
  intro m
  simpa only [pow_add,mul_assoc] using hf (m+n)

theorem limit (hg : Rapid g) (h : ∀ᶠ i in atTop, |f i| ≤ g i) : Rapid f := by
  intro m
  apply squeeze_zero_norm' _ (hg m)
  filter_upwards [h] with i hi
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (period i:ℝ)^m by positivity)]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem dominated (hg : Rapid g) (hf : ∀ᶠ i in atTop, 0 ≤ f i ∧ f i ≤ g i) : Rapid f :=
  hg.limit (hf.mono fun i h => by rw [abs_of_nonneg h.1]; exact h.2)

theorem exponential {a : ℝ} (ha : 0 < a) : Rapid (fun L => Real.exp (-a*period L)) := by
  intro m
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (period_top.const_mul_atTop ha)).const_mul (a^m)⁻¹
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun L => ?_)
  simp only [Function.comp_apply,mul_pow,neg_mul]
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

theorem exp_small (h : Rapid f) (hf : ∀ᶠ i in atTop, 0 ≤ f i) :
    Rapid (fun i => Real.exp (f i) - 1) := by
  refine (h.const_mul 2).dominated ?_
  filter_upwards [hf,h.tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hi'
  refine ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr hi),?_⟩
  have he := Real.exp_bound_div_one_sub_of_interval hi (by linarith)
  have h₂ : 1/(1-f i) ≤ 1+2*f i :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  linarith only [he,h₂]

theorem poly_exp (hf : ∀ᶠ i in atTop, 0 ≤ f i) {n : ℕ → ℕ}
    (hp : Rapid (fun i => (n i:ℝ) * f i)) : Rapid (fun i => (1+f i)^n i - 1) := by
  refine (hp.exp_small (hf.mono fun i hi => mul_nonneg (Nat.cast_nonneg _) hi)).dominated ?_
  filter_upwards [hf] with i hi
  constructor
  · exact sub_nonneg.mpr (one_le_pow₀ (by linarith))
  rw [Real.exp_nat_mul]
  exact sub_le_sub (pow_le_pow_left₀ (by positivity : 0 ≤ 1+f i)
    (by linarith only [Real.add_one_le_exp (f i)] : 1+f i ≤ Real.exp (f i)) _) le_rfl

theorem bad {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Rapid (fun L => badWeight L (beta L) r) := bad_rare hr hr'

end Rapid
end Cycles
