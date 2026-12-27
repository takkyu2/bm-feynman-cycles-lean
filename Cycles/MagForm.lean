module

public import Cycles.Positive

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

abbrev StateVec (w : Labels L) (N : ℕ) := Hall w N → ℂ

def dress (f : StateVec w N) (x : Hall w N) := (vac w N x:ℂ) * f x
def divide (v : StateVec w N) (x : Hall w N) := v x / (vac w N x:ℂ)

theorem dress_divide (v : StateVec w N) : dress (divide v) = v := by
  funext x
  rw [dress,divide,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (vac_pos x).ne')]

theorem norm_dress (f : StateVec w N) (x : Hall w N) :
    ‖dress f x‖^2 = vac w N x ^ 2 * ‖f x‖^2 := by
  rw [dress,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def diff (a : Bool) (d : Fin N → ℝ) (s : ℝ) (f : StateVec w N)
    (x y : Hall w N) (j : Ticket L N) :=
  ‖unit (s * phase a d (named x) j) * f y - f x‖^2

def magnetic (a : Bool) (d : Fin N → ℝ) (s : ℝ) (f : StateVec w N) :=
  ∑ x, ∑ y, ∑ j, cond x y j * diff a d s f x y j

theorem mag_nn (a : Bool) (d : Fin N → ℝ) (s : ℝ) (f : StateVec w N) :
    0 ≤ magnetic a d s f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (cond_nn _ _ _) (sq_nonneg _)

theorem cmarg (f : StateVec w N) :
    (∑ x, ∑ y, ∑ j, cond x y j * ‖f x‖^2) = base L * n2 (dress f) := by
  simp only [← Finset.sum_mul,cond_row,mul_assoc,← norm_dress,n2,← Finset.mul_sum]

theorem cmarg' (f : StateVec w N) :
    (∑ x, ∑ y, ∑ j, cond x y j * ‖f y‖^2) = base L * n2 (dress f) := by
  rw [sum_comm,← cmarg]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ =>
    by rw [cond_symm]

theorem cmixed (f : StateVec w N) (x y : Hall w N) (j : Ticket L N) (t : ℝ) :
    cond x y j * (unit t * f y * conj (f x)).re =
      (star (dress f x) * ((bose (named x) (named y) j:ℂ) * unit t * dress f y)).re := by
  have h : star (dress f x) * ((bose (named x) (named y) j:ℂ) * unit t * dress f y) =
      (cond x y j:ℂ) * (unit t * f y * conj (f x)) := by
    simp only [dress,Complex.star_def,map_mul,Complex.conj_ofReal,cond,Complex.ofReal_mul]
    ring
  conv_rhs => rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem diff_eq (a : Bool) (d : Fin N → ℝ) (s : ℝ) (f : StateVec w N)
    (x y : Hall w N) (j : Ticket L N) :
    cond x y j * diff a d s f x y j =
      cond x y j * ‖f y‖^2 + cond x y j * ‖f x‖^2 -
      2 * (star (dress f x) * ((bose (named x) (named y) j:ℂ) *
        unit (s * phase a d (named x) j) * dress f y)).re := by
  rw [diff,Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    norm_mul,CForm.unit_abs,one_mul,← cmixed]
  ring

theorem mag_form (a : Bool) (d : Fin N → ℝ) (s : ℝ) (f : StateVec w N) :
    magnetic a d s f = 2 * CForm.energy (H w a d s) (dress f) := by
  have hx (v : StateVec w N) :
      (star v ⬝ᵥ wave w a (character d s) *ᵥ v).re =
      ∑ x, ∑ y, ∑ j, (star (v x) * ((bose (named x) (named y) j:ℂ) *
        unit (s * phase a d (named x) j) * v y)).re := by
    simp only [mulVec,dotProduct,wave_phase,Pi.star_apply,Finset.mul_sum,Finset.sum_mul,
      Complex.re_sum]
  simp only [magnetic,diff_eq,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    cmarg,cmarg',← hx]
  rw [CForm.energy,H,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    Complex.sub_re,CForm.n2_dot,Complex.real_smul,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem energy_nn (a : Bool) (d : Fin N → ℝ) (s : ℝ) (v : StateVec w N) :
    0 ≤ CForm.energy (H w a d s) v := by
  have h := mag_nn a d s (divide v)
  rw [mag_form,dress_divide] at h
  linarith

end Cycles.Mark
