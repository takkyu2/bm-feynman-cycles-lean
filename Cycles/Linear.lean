module

public import Cycles.Component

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

variable {v : StateVec w N}

theorem sq_phase (a : Bool) (hd : ∀ i, |d i| ≤ 1) (hs : 0 ≤ s)
    (x : Named L N) (j : Ticket L N) :
    |s * phase a d x j| ≤ s := by
  rw [abs_mul,abs_of_nonneg hs]
  exact mul_le_of_le_one_right hs (phase_bd a hd x j)

theorem plain_bound (a : Bool) (hd : ∀ i, |d i| ≤ 1) (hs : 0 ≤ s)
    (f : StateVec w N) : magnetic a d 0 f ≤
      2*magnetic a d s f + 2*s^2*(base L * n2 (dress f)) := by
  rw [← cmarg' f]
  simp only [magnetic,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun j _ => ?_
  have hh := mul_le_mul_of_nonneg_left (CForm.plain (f x) (f y) (sq_phase a hd hs (named x) j))
    (cond_nn x y j)
  simp only [diff,zero_mul,CForm.unit_zero,one_mul]
  linarith only [hh]

theorem noise (h : Fits w N) (a : Bool) (hd : ∀ i, |d i| ≤ 1) (hs : 0 ≤ s)
    (hv : n2 v = 1) :
    gap L*(1-‖component v‖^2) ≤ 2*CForm.energy (H w a d s) v + s^2*base L := by
  have hh := (mag_gap h a d (divide v)).trans (plain_bound a hd hs (divide v))
  rw [mag_form,dress_divide,hv] at hh
  linarith only [hh]

theorem scale_phase (a : Bool) (d : Fin N → ℝ) (x : Named L N) (j : Ticket L N) (t : ℝ) :
    phase a (t • d) x j = t * phase a d x j := by
  simp only [phase,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

def linear (a : Bool) (d : Fin N → ℝ) (s : ℝ) (f : StateVec w N) (r : ℂ) :=
  ∑ x, ∑ y, ∑ j, cond x y j *
    ‖f y - f x + ((s*phase a d (named x) j:ℝ):ℂ)*Complex.I*r‖^2

theorem lin_bound (a : Bool) (d : Fin N → ℝ) (s : ℝ) (f : StateVec w N) (r : ℂ) :
    s^2*‖r‖^2*quad w a d ≤ linear a d s f r := by
  let u := fun x => (f x).re
  let v := fun x => (f x).im
  have he : linear a d s f r =
      varied a ((-s*r.im) • d) u + varied a ((s*r.re) • d) v := by
    simp only [linear,varied,← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
    rw [scalar_parts,scale_phase,scale_phase]
    simp only [u,v,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  rw [he,scalar_parts]
  have h₁ := (minimum w a ((-s*r.im) • d)).2 u
  have h₂ := (minimum w a ((s*r.re) • d)).2 v
  rw [quad_scale] at h₁ h₂
  linarith only [h₁,h₂]

theorem lin_compare (a : Bool) (hd : ∀ i, |d i| ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : 0 ≤ z) (f : StateVec w N) (r : ℂ) :
    z * linear a d s f r ≤ z*(1+z)*magnetic a d s f +
    (1+z)*(2*s^4*(base L * n2 (dress f)) + 2*s^2*(base L * n2 (dress (offset f r)))) := by
  rw [← cmarg' f,← cmarg' (offset f r)]
  simp only [linear,magnetic,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun j _ => ?_
  unfold diff offset
  have hh := mul_le_mul_of_nonneg_left (CForm.linearize (f x) (f y) r
    (sq_phase a hd hs (named x) j) hs' hz) (cond_nn x y j)
  linarith only [hh]

theorem reverse_bound (h : Fits w N) (a : Bool) (hd : ∀ i, |d i| ≤ 1) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (hz : 0 ≤ z) (hv : n2 v = 1) :
    z * (s^2 * ‖component v‖^2 * quad w a d) ≤
      z*(1+z)*(2*CForm.energy (H w a d s) v) +
        (1+z)*(2*s^4*base L + 2*s^2*(base L * (1 - ‖component v‖^2))) := by
  have he := (mul_le_mul_of_nonneg_left (lin_bound a d s (divide v) (component (dress (divide v))))
    hz).trans (lin_compare a hd hs hs' hz (divide v) _)
  rwa [mag_form,fluct h,dress_divide,hv,mul_one] at he

end Cycles.Mark
