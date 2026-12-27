module

public import Cycles.Wave

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

abbrev Test (N : ℕ) := (Fin N → ℤ) → ℝ

def Moderate (f : Test N) (b : ℝ) (m : ℕ) :=
  0 ≤ b ∧ ∀ d, |f d| ≤ b * (∑ i, |(d i:ℝ)|)^m

def block (w : Labels L) (t : ℝ) (a : Bool) (p : Perm N) (f : Test N) (k : ℕ) :=
  factor L t k * ∑ x : Hall w N, ∑ r : Trail L N k,
    closed (named x) p r * f (travel a (named x) r)

def obs (w : Labels L) (t : ℝ) (a : Bool) (p : Perm N) (f : Test N) :=
  ∑' k, block w t a p f k

variable {t b : ℝ} {m : ℕ} {f : Test N} (a : Bool) (p : Perm N)

theorem factor_eq (s : State L) (t r : ℝ) (k : ℕ) :
    factor L t k = Real.exp (t*(bare s r + spinFloor L)) * coeff s t r k := by
  rw [factor,coeff,← mul_assoc,← Real.exp_add]
  congr 2;unfold base;ring

theorem block_nn (w : Labels L) (ht : 0 ≤ t) (hf : ∀ d, 0 ≤ f d) (k : ℕ) :
    0 ≤ block w t a p f k :=
  mul_nonneg (factor_nn ht _ _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (closed_nonneg _ _ _) (hf _))

theorem block_major (x : Hall w N) (ht : 0 ≤ t) (hf : Moderate f b m) (k : ℕ) :
    |factor L t k * ∑ r : Trail L N k, closed (named x) p r * f (travel a (named x) r)| ≤
    (Real.exp (t*(bare (named x).1 0 + spinFloor L)) * multiplicity (named x).1 * b) *
    ((k:ℝ)^m * Path.mass (named x).1 t 0 k) := by
  have hc : ∑ r : Trail L N k, closed (named x) p r ≤
      (multiplicity (named x).1:ℝ) * (driver L ^ k) (named x).1 (named x).1 := by
    rw [← start_mass (named x).2 k]
    exact single_le_sum (f := fun q => ∑ r : Trail L N k, closed (named x) q r)
      (fun _ _ => sum_nonneg fun _ _ => closed_nonneg _ _ _) (mem_univ p)
  have he : |∑ r : Trail L N k, closed (named x) p r * f (travel a (named x) r)| ≤
      (∑ r : Trail L N k, closed (named x) p r) * (b*k^m:ℝ) := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    rw [abs_mul,abs_of_nonneg (closed_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left ((hf.2 _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (Path.cost _ _ _) _) hf.1))
      (closed_nonneg _ _ _)
  rw [abs_mul,abs_of_nonneg (factor_nn ht L k)]
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right hc
    (mul_nonneg hf.1 (by positivity)))) (factor_nn ht L k)).trans_eq ?_
  rw [factor_eq (named x).1 t 0 k,Path.mass]
  ring

theorem obs_sum (w : Labels L) (ht : 0 ≤ t) (hf : Moderate f b m) :
    HasSum (block w t a p f) (obs w t a p f) := by
  apply Summable.hasSum
  simp only [show block w t a p f = fun k => ∑ x : Hall w N, factor L t k *
    ∑ r : Trail L N k, closed (named x) p r * f (travel a (named x) r) by
      funext k;rw [block,Finset.mul_sum]]
  refine summable_sum fun x _ => ?_
  refine Summable.of_norm_bounded ((moment (named x).1 ht 0 m).1.mul_left
    (Real.exp (t*(bare (named x).1 0 + spinFloor L)) * multiplicity (named x).1 * b)) fun k => ?_
  rw [Real.norm_eq_abs];exact block_major a p x ht hf k

theorem moderate_const (N : ℕ) (c : ℝ) : Moderate (fun _ : Fin N → ℤ => c) |c| 0 :=
  ⟨abs_nonneg _,fun _ => by rw [pow_zero,mul_one]⟩

theorem obs_const (w : Labels L) (t c : ℝ) :
    obs w t a p (fun _ => c) = seam w N t p * c := by
  have he (x : Hall w N) := amplitude_sum t a (φ := fun _ => (1:ℝ)) rfl
    (by simp) x p
  have hh := hasSum_sum (s := univ) (f := fun x k => factor L t k *
    ∑ r : Trail L N k, closed (named x) p r) (a := fun x =>
    heat t (G w N) x ((rename w N).act x p)) (fun x _ => by
      simpa only [smul_eq_mul,mul_one,flat] using he x)
  refine HasSum.tsum_eq (((hh.mul_right c).congr_fun ?_) :
    HasSum (block w t a p (fun _ => c)) (seam w N t p*c))
  intro k
  simp only [block,← Finset.mul_sum,← Finset.sum_mul,mul_assoc]

end Cycles.Mark
