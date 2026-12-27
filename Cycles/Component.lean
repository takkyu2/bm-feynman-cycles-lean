module

public import Cycles.MagForm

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

def component (v : StateVec w N) := (fun x => (vac w N x:ℂ)) ⬝ᵥ v

def offset (f : StateVec w N) (r : ℂ) := fun x => f x - r

theorem re_component (f : StateVec w N) :
    (component (dress f)).re = vac w N ⬝ᵥ density (fun x => (f x).re) := by
  simp [component,dotProduct,Complex.re_sum,density,dress]

theorem im_component (f : StateVec w N) :
    (component (dress f)).im = vac w N ⬝ᵥ density (fun x => (f x).im) := by
  simp [component,dotProduct,Complex.im_sum,density,dress]

theorem norm_parts (f : StateVec w N) :
    n2 (dress f) =
      density (fun x => (f x).re) ⬝ᵥ density (fun x => (f x).re) +
      density (fun x => (f x).im) ⬝ᵥ density (fun x => (f x).im) := by
  rw [n2,dotProduct,dotProduct,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [norm_dress]
  simp only [density]
  linear_combination (vac w N x)^2 * Complex.sq_norm_sub_sq_re (f x)

theorem scalar_parts (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  linarith only [Complex.sq_norm_sub_sq_re z]

theorem component_change (p : Perm N) (v : StateVec w N) :
    component (fun x => v ((rename w N).act x p)) = component v := by
  unfold component dotProduct
  exact Equiv.sum_comp ((rename w N).equ p) (fun x => (vac w N x:ℂ)*v x)

theorem component_sum (U : Matrix (Hall w N) (Hall w N) ℂ)
    {A : Matrix (Hall w N) (Hall w N) ℂ} {d : Hall w N → ℝ}
    (h : Fits w N) (hu : CForm.Frame A U d) :
    ∑ i, ‖component (U.col i)‖^2 = 1 := by
  let v := fun x => (vac w N x:ℂ)
  have he (i) : (Uᴴ *ᵥ v) i = conj (component (U.col i)) := by
    simp only [mulVec,dotProduct,conjTranspose_apply,Complex.star_def,component,map_sum,
      map_mul,col_apply,Complex.conj_ofReal,v]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hv : n2 v = 1 := by
    simpa only [n2,v,Complex.norm_real,Real.norm_eq_abs,sq_abs,← sq,dotProduct] using vac_unit h
  simpa only [he,RCLike.norm_conj,hv] using hu.parseval v

theorem offset_real (h : Fits w N) (v : Hall w N → ℝ) (r : ℝ) :
    density (fun x => v x - r) ⬝ᵥ density (fun x => v x - r) =
      density v ⬝ᵥ density v - 2*r*(vac w N ⬝ᵥ density v) + r^2 := by
  have he : density (fun x => v x - r) = density v - r • vac w N := by
    funext x;simp [density];ring
  rw [he,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,vac_unit h,dotProduct_comm (density v) (vac w N)]
  simp only [smul_eq_mul];ring

theorem fluct (h : Fits w N) (f : StateVec w N) :
    n2 (dress (offset f (component (dress f)))) = n2 (dress f) - ‖component (dress f)‖^2 := by
  rw [norm_parts,norm_parts,scalar_parts]
  simp only [offset,Complex.sub_re,Complex.sub_im,offset_real h,re_component,im_component]
  ring

theorem real_gap (h : Fits w N) (a : Bool) (v : Hall w N → ℝ) :
    2*gap L*(density v ⬝ᵥ density v - (vac w N ⬝ᵥ density v)^2) ≤ varied a 0 v := by
  rw [form]
  linarith only [(gap_result h).2.2.2.2 (density v)]

theorem mag_gap (h : Fits w N) (a : Bool) (d : Fin N → ℝ) (f : StateVec w N) :
    2*gap L*(n2 (dress f) - ‖component (dress f)‖^2) ≤ magnetic a d 0 f := by
  let r := fun x => (f x).re
  let i := fun x => (f x).im
  have ht : magnetic a d 0 f = varied a 0 r + varied a 0 i := by
    simp only [magnetic,varied,← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
    simp only [diff,zero_mul,CForm.unit_zero,one_mul,scalar_parts,Complex.sub_re,Complex.sub_im,
      r,i,phase,Pi.zero_apply,sum_const_zero,add_zero,mul_add]
  rw [ht,norm_parts,scalar_parts,re_component,im_component]
  linarith only [real_gap h a r,real_gap h a i]

end Cycles.Mark
