module

public import Cycles.Scatter

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

variable (x y : Hall w N) (j : Ticket L N)

def cond (x y : Hall w N) (j : Ticket L N) :=
  vac w N x * bose (named x) (named y) j * vac w N y

theorem cond_nn : 0 ≤ cond x y j := by
  have hb : 0 ≤ bose (named x) (named y) j :=
    div_nonneg (mul_nonneg (rate_nonneg _ _ _) (root_pos _).le) (root_pos _).le
  exact mul_nonneg (mul_nonneg (vac_pos _).le hb) (vac_pos _).le

theorem cond_symm : cond x y j = cond y x j := by
  rw [cond,cond,balanced];ring

theorem cond_zero (he : rate (named x) (named y) j = 0) : cond x y j = 0 := by
  simp [cond,bose,he]

theorem cond_total : ∑ j, cond x y j = vac w N x * walk w N x y * vac w N y := by
  simp only [cond,walk,of_apply,Finset.mul_sum,Finset.sum_mul]

theorem cond_row : (∑ y, ∑ j, cond x y j) = base L * vac w N x ^ 2 := by
  have he := congrFun (walk_vac w N) x
  rw [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at he
  simp only [cond_total,mul_assoc,← Finset.mul_sum]
  rw [he];ring

theorem cond_rate (b : Bit L) (i : Fin N) :
    cond x y (some (b,i)) = weight w N x.1 * ratio x.1 b *
      rate (named x) (named y) (some (b,i)) := by
  by_cases hh : moves (named x) (named y) b i
  · have hy : y.1 = flip x.1 b := hh.1.2.1
    rw [cond,bose,← vac_sq x,vac,vac,hy,ratio]
    have hx := root_pos (named x)
    have hy' := root_pos (named y)
    have hp := psi_pos x.1
    field_simp
  simp [cond,bose,rate,hh]

theorem cond_none (hne : x ≠ y) : cond x y none = 0 := by
  apply cond_zero
  rw [rate,ite_eq_right (named_inj.ne hne)]

def density (f : Hall w N → ℝ) (x : Hall w N) := vac w N x * f x
def undress (f : Hall w N → ℝ) (x : Hall w N) := f x / vac w N x

theorem restore (f : Hall w N → ℝ) : density (undress f) = f := by
  funext x
  rw [density,undress,mul_div_cancel₀ _ (vac_pos _).ne']

theorem recover (f : Hall w N → ℝ) : undress (density f) = f := by
  funext x
  rw [undress,density,mul_div_cancel_left₀ _ (vac_pos _).ne']

def varied (a : Bool) (d : Fin N → ℝ) (f : Hall w N → ℝ) :=
  ∑ x, ∑ y, ∑ j, cond x y j * (f y - f x + phase a d (named x) j)^2

theorem varied_nn (a : Bool) (d : Fin N → ℝ) (f : Hall w N → ℝ) :
    0 ≤ varied a d f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (cond_nn _ _ _) (sq_nonneg _)

theorem marg (f : Hall w N → ℝ) :
    (∑ x, ∑ y, ∑ j, cond x y j * (f x)^2) = base L * (density f ⬝ᵥ density f) := by
  simp only [← Finset.sum_mul,cond_row]
  rw [dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun x _ => by rw [density];ring

theorem marg' (f : Hall w N → ℝ) :
    (∑ x, ∑ y, ∑ j, cond x y j * (f y)^2) = base L * (density f ⬝ᵥ density f) := by
  rw [sum_comm,← marg]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ =>
    by rw [cond_symm]

theorem cross_form (v u : Hall w N → ℝ) :
    (∑ x, ∑ y, ∑ j, cond x y j * (v x * u y)) = density v ⬝ᵥ walk w N *ᵥ density u := by
  simp only [← Finset.sum_mul,cond_total,mulVec,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold density;ring

theorem form (a : Bool) (f : Hall w N → ℝ) :
    varied a 0 f = 2*(density f ⬝ᵥ G w N *ᵥ density f) := by
  have he (x y : Hall w N) (j : Ticket L N) :
      cond x y j * (f y - f x + phase a 0 (named x) j)^2 =
      cond x y j * (f x)^2 + cond x y j * (f y)^2 - 2*(cond x y j * (f x * f y)) := by
    have hz : phase a 0 (named x) j = 0 := by simp [phase]
    rw [hz];ring
  simp only [varied,he,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,marg,marg',cross_form]
  rw [G,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul];ring

end Cycles.Mark
