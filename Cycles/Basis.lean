module

public import Cycles.Parts
public import Cycles.SpinLow

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

def psi (L : ℕ) := (Spin.spin_ground L).choose

theorem psi_pos (x : Word L) : 0 < psi L x := (Spin.spin_ground L).choose_spec.1 x

theorem psi_unit (L : ℕ) : psi L ⬝ᵥ psi L = 1 := (Spin.spin_ground L).choose_spec.2.1

theorem psi_eigen (L : ℕ) : spinK L *ᵥ psi L = spinFloor L • psi L :=
  (Spin.spin_ground L).choose_spec.2.2.1

def ratio (η : Word L) (b : Bit L) := psi L (flip η b) / psi L η

theorem ratio_bd (η : Word L) (b : Bit L) : 1/5 ≤ ratio η b ∧ ratio η b ≤ 5 :=
  (Spin.spin_ground L).choose_spec.2.2.2 η b

theorem ratio_pos (η : Word L) (b : Bit L) : 0 < ratio η b :=
  lt_of_lt_of_le (by norm_num) (ratio_bd η b).1

def vac (w : Labels L) (N : ℕ) (x : Hall w N) := psi L x.1 / root (named x)
def weight (w : Labels L) (N : ℕ) (η : Word L) :=
  psi L η ^ 2 / (ways (liftSpin w η) N:ℝ)

theorem vac_pos (x : Hall w N) : 0 < vac w N x := div_pos (psi_pos _) (root_pos _)

theorem weight_nn (w : Labels L) (N : ℕ) (η : Word L) : 0 ≤ weight w N η :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem vac_sq (x : Hall w N) : vac w N x ^ 2 = weight w N x.1 := by
  rw [vac,div_pow,root_sq];rfl

theorem weight_mul (h : Fits w N) (η : Word L) :
    weight w N η * ways (liftSpin w η) N = psi L η ^ 2 :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr (ways_pos (size_full η h))).ne'

theorem weight_sum (h : Fits w N) : ∑ η, weight w N η * ways (liftSpin w η) N = 1 := by
  simp_rw [weight_mul h,sq]
  exact psi_unit L

theorem vac_unit (h : Fits w N) : vac w N ⬝ᵥ vac w N = 1 := by
  rw [dotProduct,Fintype.sum_sigma,← weight_sum h]
  refine sum_congr rfl fun η _ => ?_
  simp only [← sq,vac_sq,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_comm];rfl

def base (L : ℕ) := Path.shift L - spinFloor L

def walk (w : Labels L) (N : ℕ) : Matrix (Hall w N) (Hall w N) ℝ :=
  of fun x y => ∑ j, bose (named x) (named y) j

def G (w : Labels L) (N : ℕ) : Matrix (Hall w N) (Hall w N) ℝ :=
  base L • 1 - walk w N

theorem G_symm (w : Labels L) (N : ℕ) : (G w N)ᵀ = G w N := by
  have hs : (walk w N)ᵀ = walk w N := by
    ext x y
    exact sum_congr rfl fun j _ => balanced _ _ j
  rw [G,transpose_sub,transpose_smul,transpose_one,hs]

theorem walk_entry (x y : Hall w N) : walk w N x y =
    lifted L N (named x) (named y) * root (named y) / root (named x) := by
  simp only [walk,of_apply,bose,lifted,Finset.sum_mul,sum_div]

theorem walk_nn (x y : Hall w N) : 0 ≤ walk w N x y := by
  rw [walk_entry]
  exact div_nonneg (mul_nonneg (lifted_nonneg _ _) (root_pos _).le) (root_pos _).le

set_option synthInstance.maxSize 512 in
theorem G_heat (w : Labels L) (N : ℕ) (t : ℝ) :
    heat t (G w N) = Real.exp (-t*base L) • NormedSpace.exp (t • walk w N) := by
  rw [heat,G,smul_sub,smul_smul,neg_smul,sub_neg_eq_add,add_comm _ (t • walk w N),Kernel.exp_shift]

theorem heat_nn {t : ℝ} (ht : 0 ≤ t) (x y : Hall w N) : 0 ≤ heat t (G w N) x y := by
  rw [G_heat,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (Kernel.exp_entry_nonneg
    (K := t • walk w N) (fun i j => mul_nonneg ht (walk_nn _ _)) x y)

theorem G_act (x y : Hall w N) (p : Perm N) :
    G w N ((rename w N).act x p) ((rename w N).act y p) = G w N x y := by
  have he : (rename w N).act x p = (rename w N).act y p ↔ x = y :=
    ((rename w N).equ p).injective.eq_iff
  simp only [G,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,he,walk_entry,named_act,
    relabel_unchanged]
  rfl

theorem G_commutes (w : Labels L) (N : ℕ) (p : Perm N) :
    G w N * (rename w N).matrix p = (rename w N).matrix p * G w N := by
  ext x y
  rw [Swap.Action.mul_mat,Swap.Action.mat_mul,← G_act x _ p,Swap.Action.mul,
    inv_mul_cancel,Swap.Action.one]

end Cycles.Mark
