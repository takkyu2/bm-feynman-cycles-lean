module

public import Cycles.Tilt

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

/-- Linear operations without a common polynomial majorant. -/
def Integral (w : Labels L) (t : ℝ) (a : Bool) (p : Perm N) (f : Test N) (x : ℝ) :=
  HasSum (block w t a p f) x

namespace Integral

variable {x y : ℝ} {f g : Test N}

theorem add (hf : Integral w t a p f x) (hg : Integral w t a p g y) :
    Integral w t a p (fun v => f v + g v) (x+y) := by
  exact ((HasSum.add hf hg).congr_fun fun i => by simp only [block,mul_add,sum_add_distrib])

theorem sub (hf : Integral w t a p f x) (hg : Integral w t a p g y) :
    Integral w t a p (fun v => f v - g v) (x-y) := by
  exact ((HasSum.sub hf hg).congr_fun fun i => by simp only [block,mul_sub,sum_sub_distrib])

theorem scale (hf : Integral w t a p f x) (c : ℝ) :
    Integral w t a p (fun v => c * f v) (c*x) := by
  refine (HasSum.mul_left c hf).congr_fun fun i => ?_
  simp only [block,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem le (hf : Integral w t a p f x) (hg : Integral w t a p g y) (ht : 0 ≤ t)
    (h : ∀ v, f v ≤ g v) : x ≤ y :=
  hasSum_le (fun _ => mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (h _) (closed_nonneg _ _ _)) (factor_nn ht _ _)) hf hg

theorem eq (hf : Integral w t a p f x) : obs w t a p f = x := HasSum.tsum_eq hf

theorem const (w : Labels L) (a : Bool) (p : Perm N) (ht : 0 ≤ t) (c : ℝ) :
    Integral w t a p (fun _ => c) (seam w N t p * c) := by
  rw [← obs_const a p w t c]
  exact obs_sum a p w ht (moderate_const N c)

theorem one (w : Labels L) (a : Bool) (p : Perm N) (ht : 0 ≤ t) :
    Integral w t a p (fun _ => 1) (seam w N t p) := by
  simpa only [mul_one] using const w a p ht 1

theorem power (w : Labels L) (a : Bool) (p : Perm N) (ht : 0 ≤ t)
    (hd : ∀ i, |d i| ≤ 1) (m : ℕ) :
    Integral w t a p (fun v => disp L d v ^ m) (obs w t a p (fun v => disp L d v ^ m)) :=
  obs_sum a p w ht (disp_power L hd m)

end Integral

def remainder (z x : ℝ) := Real.cos (z*x) - 1 + (z^2/2)*x^2

theorem remainder_nn (z x : ℝ) : 0 ≤ remainder z x := by
  unfold remainder;linarith only [Real.one_sub_sq_div_two_le_cos (x := z*x)]

theorem remainder_bd (z x : ℝ) : remainder z x ≤ z^4*x^4 := by
  unfold remainder
  by_cases h : |z*x| ≤ 1
  · have ht := (abs_le.mp (Real.cos_bound h)).2
    rw [← abs_pow,abs_of_nonneg (show 0 ≤ (z*x)^4 by positivity)] at ht
    linarith only [ht,pow_nonneg (sq_nonneg (z*x)) 2]
  have hm : 1 ≤ (z*x)^2 := by
    rw [← sq_abs];exact one_le_pow₀ (le_of_not_ge h)
  linarith only [Real.cos_le_one (z*x),mul_le_mul_of_nonneg_left hm (sq_nonneg (z*x)),
    sq_nonneg (z*x)]

def second (w : Labels L) (a : Bool) (p : Perm N) (d : Fin N → ℝ) :=
  obs w (beta L) a p (fun v => disp L d v ^ 2)

def loss (w : Labels L) (a : Bool) (p : Perm N) (d : Fin N → ℝ) (z : ℝ) :=
  obs w (beta L) a p (cosine d (z/width L)) - seam w N (beta L) p + (z^2/2)*second w a p d

theorem loss_integral (w : Labels L) (a : Bool) (p : Perm N)
    (hd : ∀ i, |d i| ≤ 1) (z : ℝ) :
    Integral w (beta L) a p (fun v => remainder z (disp L d v)) (loss w a p d z) := by
  have h := (beta_pos L).le
  have hcos : Integral w (beta L) a p (fun v => Real.cos (z*disp L d v))
      (obs w (beta L) a p (cosine d (z/width L))) := by
    rw [show (fun v => Real.cos (z*disp L d v)) = cosine d (z/width L) by
      funext v;rw [cosine,disp];congr 1;ring]
    exact obs_sum a p w h (cosine_bd _ _)
  exact (hcos.sub (Integral.one w a p h)).add ((Integral.power w a p h hd 2).scale (z^2/2))

theorem loss_bound (hl : Late L) (h : Fits w N) (a : Bool) (p : Perm N)
    (hd : ∀ i, |d i| ≤ 1) (z : ℝ) :
    0 ≤ loss w a p d z ∧ loss w a p d z ≤ z^4*(cost4 L * 2) := by
  have hb := (beta_pos L).le
  have hi := loss_integral w a p hd z
  constructor
  · simpa only [mul_zero] using (Integral.const w a p hb 0).le hi hb
      (fun v => remainder_nn z (disp L d v))
  exact (hi.le ((Integral.power w a p hb hd 4).scale (z^4)) hb
    (fun v => remainder_bd _ _)).trans
      (mul_le_mul_of_nonneg_left (fourth hl h a p hd) (by positivity))

end Cycles.Mark
