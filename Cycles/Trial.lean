module

public import Cycles.Linear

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

variable {v : StateVec w N} {U : Matrix (Hall w N) (Hall w N) ℂ} {ev : Hall w N → ℝ}

def trial (f : Hall w N → ℝ) (s : ℝ) (x : Hall w N) := unit (s*f x)

theorem trial_unit (h : Fits w N) (f : Hall w N → ℝ) (s : ℝ) :
    n2 (dress (trial f s)) = 1 := by
  simp only [n2,norm_dress,trial,CForm.unit_abs,one_pow,mul_one]
  simp only [sq]
  exact vac_unit h

theorem trial_bound (a : Bool) (d : Fin N → ℝ) (s : ℝ) (f : Hall w N → ℝ) :
    magnetic a d s (trial f s) ≤ s^2 * varied a d f := by
  simp only [magnetic,varied,Finset.mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun j _ => ?_
  rw [diff,trial,trial,← CForm.unit_plus,mul_left_comm (s^2)]
  exact mul_le_mul_of_nonneg_left ((CForm.unit_diff _ _).trans_eq (by ring)) (cond_nn _ _ _)

theorem min_upper (h : Fits w N) (hu : CForm.Frame (H w a d s) U ev)
    {i : Hall w N} (hi : ∀ j, ev i ≤ ev j) :
    2*ev i ≤ s^2 * quad w a d := by
  obtain ⟨v,hv⟩ := (minimum w a d).1
  have hp := hu.rayleigh hi (dress (trial v s))
  rw [trial_unit h,mul_one] at hp
  have hh := trial_bound a d s v
  rw [mag_form,hv] at hh
  linarith only [hp,hh]

theorem half (h : Fits w N) (hd : ∀ i, |d i| ≤ 1) (hs : 0 ≤ s)
    (hsm : 1000*s^2*volume L ≤ gap L) (hv : n2 v = 1)
    (he : CForm.energy (H w a d s) v ≤ gap L/8) : 1/2 < ‖component v‖^2 := by
  apply lt_of_mul_lt_mul_left _ (gap_pos L).le
  linarith only [noise h a hd hs hv,he,hsm,gap_pos L,
    mul_le_mul_of_nonneg_left (base_bounds L).2 (sq_nonneg s)]

theorem above (h : Fits w N) (hd : ∀ i, |d i| ≤ 1) (hs : 0 ≤ s)
    (hsm : 1000*s^2*volume L ≤ gap L) (hu : CForm.Frame (H w a d s) U ev)
    {i : Hall w N} (hi : ∀ j, ev i ≤ ev j) :
    ev i < gap L/8 ∧ 1/2 < ‖component (U.col i)‖^2 ∧ ∀ j, j ≠ i → gap L/8 ≤ ev j := by
  have he : ev i < gap L/8 := by
    linarith only [min_upper h hu hi,hsm,gap_pos L,
      mul_le_mul_of_nonneg_left (quad_upper h a hd) (sq_nonneg s)]
  have hm (j) (hj : ev j ≤ gap L/8) : 1/2 < ‖component (U.col j)‖^2 :=
    half (a := a) h hd hs hsm (hu.unit j) ((hu.form j).le.trans hj)
  refine ⟨he,hm i he.le,fun j hj => ?_⟩
  by_contra! ht
  have hx := component_sum U h hu
  rw [← add_sum_erase _ _ (mem_univ i)] at hx
  have hy := single_le_sum (s := univ.erase i) (f := fun k => ‖component (U.col k)‖^2)
    (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  linarith only [hx,hy,hm i he.le,hm j ht.le]

theorem equivariant (s : ℝ) (hs : d ∘ p = d) (v : StateVec w N) (x : Hall w N) :
    (H w a d s *ᵥ (fun y => v ((rename w N).act y p))) x =
      (H w a d s *ᵥ v) ((rename w N).act x p) := by
  refine sum_equiv ((rename w N).equ p) (by simp) fun y _ => ?_
  have hh := change_H w a d s p x y
  rw [hs] at hh
  change H w a d s x y * v ((rename w N).act y p) =
    H w a d s ((rename w N).act x p) ((rename w N).act y p) * _
  rw [hh];rfl

theorem invariant (hp : d ∘ p = d) (hu : CForm.Frame (H w a d s) U ev)
    {i : Hall w N} (hi : ∀ j, j ≠ i → ev i < ev j) (hm : 1/2 < ‖component (U.col i)‖^2) :
    ∀ x, U.col i ((rename w N).equ p x) = U.col i x := by
  let u := U.col i
  let v := fun x => u ((rename w N).act x p)
  have he : H w a d s *ᵥ v = (ev i:ℂ) • v := by
    funext x
    rw [show (H w a d s *ᵥ v) x = _ from equivariant s hp u x]
    unfold u
    rw [hu.eigen];rfl
  obtain ⟨c,hc⟩ := hu.simple hi he
  have hcomp : component v = component (U.col i) := component_change p u
  rw [hc,component,dotProduct_smul,smul_eq_mul,← component] at hcomp
  have hn : component (U.col i) ≠ 0 := by intro h;rw [h] at hm;norm_num at hm
  have ht : c = 1 := mul_right_cancel₀ hn (hcomp.trans (one_mul _).symm)
  rw [ht,one_smul] at hc
  exact congrFun hc

end Cycles.Mark
