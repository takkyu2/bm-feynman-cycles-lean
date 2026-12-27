module

public import Cycles.Taylor

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

open scoped ComplexConjugate
open CForm (n2 unit)
variable {t s z : ℝ} {p : Perm N}

def blur (L : ℕ) := residual L + error L 1

theorem blur_rapid : Rapid blur := residual_rapid.add (error_rapid one_pos)

theorem loss_approx (hl : Late L) (h : Fits w N) (a : Bool)
    (hd : ∀ i, |d i| ≤ 1) (hp : d ∘ p = d) (hz : 0 < z) (hz' : z ≤ 1) :
    |loss w a p d z - (z^2/2)*(second w a p d - quad w a d/volume L)| ≤
      blur L + 1000*z^3 := by
  have hc := abs_le.mp (cosine_close hl h a hd hp hz hz')
  have hs := abs_le.mp (hl.near h p)
  rw [loss,blur,abs_le]
  constructor <;> linarith only [hc.1,hc.2,hs.1,hs.2]

theorem moment_bound (hl : Late L) (h : Fits w N) (a : Bool)
    (hd : ∀ i, |d i| ≤ 1) (hp : d ∘ p = d) (hz : 0 < z) (hz' : z ≤ 1)
    (hb : blur L ≤ z^3) (hc : z*cost4 L ≤ 1) :
    |second w a p d - quad w a d / volume L| ≤ 3000*z := by
  have hx := abs_le.mp (loss_approx hl h a hd hp hz hz')
  have he := loss_bound hl h a p hd z
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (pow_pos hz 2) <;>
    linarith only [he.1,he.2,hx.1,hx.2,hb,mul_le_mul_of_nonneg_left hc
      (pow_nonneg hz.le 3),pow_nonneg hz.le 3]

theorem thin (m : ℕ) : ∀ᶠ L in atTop,
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ blur L ≤ z^3 ∧ z*cost4 L ≤ 1 ∧
      3000*z ≤ 1/(period L:ℝ)^m := by
  filter_upwards [period_top.eventually (eventually_ge_atTop (384*Real.exp 56)),
    period_top.eventually (eventually_ge_atTop 3000),
    (blur_rapid (3*(m+21))).eventually (ge_mem_nhds one_pos)] with L hc hl hb
  let x : ℝ := period L
  have hx : 1 ≤ x := by unfold x;exact_mod_cast period_pos L
  have hx' := lt_of_lt_of_le one_pos hx
  refine ⟨1/x^(m+21),by positivity,one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hx) |>.trans
    (by norm_num),?_,?_,?_⟩
  · rw [div_pow,one_pow,le_div_iff₀ (by positivity),← pow_mul,Nat.mul_comm,mul_comm]
    exact hb
  · rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    refine le_trans ?_ (pow_le_pow_right₀ hx (by omega : 21 ≤ m+21))
    rw [cost4,show x^21 = x*x^20 by ring]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_add,
      mul_comm (3000:ℝ)]
    exact mul_le_mul_of_nonneg_left (hl.trans (le_self_pow₀ hx (by decide : (21:ℕ) ≠ 0)))
      (by positivity)

/-- Control is uniform also over the marked subset and the permutation. -/
def Accurate (L m : ℕ) := ∀ {N : ℕ} {w : Labels L} {d : Fin N → ℝ} {p : Perm N},
  Fits w N → ∀ a : Bool, (∀ i, |d i| ≤ 1) → d ∘ p = d →
    |second w a p d - quad w a d / volume L| ≤ 1/(period L:ℝ)^m

theorem second_small (m : ℕ) : ∀ᶠ L in atTop, Accurate L m := by
  filter_upwards [eventually_late,thin m] with L hl ht
  obtain ⟨z,hz,hz',hb,hc,he⟩ := ht
  intro N w d p h a hd hp
  exact (moment_bound hl h a hd hp hz hz' hb hc).trans he

end Cycles.Mark
