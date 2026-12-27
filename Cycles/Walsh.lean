module

public import Cycles.Jordan
public import Cycles.RealForm

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix RForm
variable {α : Type} [Fintype α] [DecidableEq α]

def entry (a b : Bool) : ℝ := if a then 1 else sign b

def had (α : Type) [Fintype α] : Mat α := Matrix.of fun x y => ∏ i, entry (x i) (y i)

theorem entry_t (a b : Bool) : entry a b = entry b a := by cases a <;> cases b <;> norm_num [entry,sign,zsign]

theorem entry_turn (a b : Bool) : entry (!a) b = sign b * entry a b := by
  cases a <;> cases b <;> norm_num [entry,sign,zsign]

omit [DecidableEq α] in
theorem had_t (α : Type) [Fintype α] : (had α)ᵀ = had α := by
  ext x y
  exact prod_congr rfl fun i _ => entry_t _ _

theorem had_sq (α : Type) [Fintype α] [DecidableEq α] :
    had α * had α = (2:ℝ)^Fintype.card α • (1:Mat α) := by
  have h (a b : Bool) : ∑ c, entry a c * entry c b = if a = b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [entry,Fintype.sum_bool,sign,zsign]
  ext x y
  simp only [Matrix.mul_apply,had,of_apply,← prod_mul_distrib,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul]
  rw [← Fintype.prod_sum (fun i c => entry (x i) c * entry c (y i))]
  simp only [h,Fintype.prod_ite_zero,← funext_iff,prod_const,card_univ,mul_ite,mul_one,mul_zero]

theorem had_turn (i : α) (x y : Space α) : had α (turn i x) y = sign (y i) * had α x y := by
  simp only [had,of_apply]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => entry (x j) (y j)) (mem_univ i)]
  rw [turn_eq,Function.update_self,entry_turn,mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem dual_z (i : α) (v : Vec α) (x : Space α) :
    (had α *ᵥ (zed i *ᵥ v)) x = (had α *ᵥ v) (turn i x) := by
  conv_lhs => rw [mulVec,dotProduct]
  conv_rhs => rw [mulVec,dotProduct]
  refine sum_congr rfl fun y _ => ?_
  rw [zed_vec,had_turn];ring

theorem dual_x_matrix (i : α) : had α * ex i = zed i * had α := by
  have he : had α * zed i = ex i * had α := by
    apply mulVec_injective;funext v x
    rw [← mulVec_mulVec,← mulVec_mulVec,ex_vec,dual_z]
  simpa only [transpose_mul,had_t,zed_t,ex_t] using congrArg Matrix.transpose he.symm

theorem dual_x (i : α) (v : Vec α) (x : Space α) :
    (had α *ᵥ (ex i *ᵥ v)) x = sign (x i) * (had α *ᵥ v) x := by
  rw [mulVec_mulVec,dual_x_matrix,← mulVec_mulVec,zed_vec]

theorem dual_mask (S : Finset α) (v : Vec α) (x : Space α) :
    (had α *ᵥ (mask S *ᵥ v)) x = (∏ i ∈ S, sign (x i)) * (had α *ᵥ v) x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [mask_insert _ hi,← mulVec_mulVec,dual_x,prod_insert hi,ih,mul_assoc]

theorem had_norm (v w : Vec α) : (had α *ᵥ v) ⬝ᵥ (had α *ᵥ w) =
    (2:ℝ)^Fintype.card α * (v ⬝ᵥ w) := by
  have h := move (had α) v (had α *ᵥ w)
  rw [had_t,mulVec_mulVec,had_sq,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul] at h
  exact h.symm

theorem had_ne {v : Vec α} (h : v ≠ 0) : had α *ᵥ v ≠ 0 := by
  apply mt dotProduct_self_eq_zero.mpr
  rw [had_norm]
  exact (mul_pos (by positivity) (sq_pos h)).ne'

theorem dual_ring (p : α → α) (v : Vec α) (x : Space α) :
    (had α *ᵥ (ising p *ᵥ v)) x = -∑ i, ((had α *ᵥ v) (turn (p i) (turn i x)) +
      sign (x i) * (had α *ᵥ v) x) := by
  simp only [ising,neg_mulVec,mulVec_neg,sum_mulVec,mulVec_sum,Pi.neg_apply,
    Finset.sum_apply,add_mulVec,mulVec_add,Pi.add_apply,← mulVec_mulVec,dual_z,dual_x]

end Cycles.Spin
