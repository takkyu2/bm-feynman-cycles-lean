module

public import Cycles.Vacuum
public import Cycles.Dominance
public import Cycles.Diagonal

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n : ℕ} {U E : Matrix (Fin n) (Fin n) ℝ}

def lowerOp (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) := rotated U i - majB i
def bond (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) := majB i * rotated U j

theorem bond_t (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (bond U i j)ᵀ = bond U i j := by
  rw [bond,transpose_mul,rot_t,majB_t,mul_neg,rot_b,neg_neg]

theorem lower_pair (hu : U * Uᵀ = 1) (i j : Fin n) :
    (lowerOp U i)ᵀ * lowerOp U j + (lowerOp U j)ᵀ * lowerOp U i =
      (if i = j then (4:ℝ) • (1:Mat (Fin n)) else 0) +
      (2:ℝ) • (bond U i j + bond U j i) := by
  simp only [lowerOp,transpose_sub,rot_t,majB_t,sub_neg_eq_add,add_mul,mul_sub,rot_b,
    sub_neg_eq_add,bond,two_smul]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,rot_sq hu,majB_sq,show (4:ℝ) = 2+2 by norm_num,add_smul,two_smul]
    abel
  rw [ite_eq_right he,rot_anti hu he,bb_anti he];abel

theorem lower_self (hu : U * Uᵀ = 1) (i : Fin n) (v : Vec (Fin n)) :
    (lowerOp U i *ᵥ v) ⬝ᵥ (lowerOp U i *ᵥ v) =
      2*(v ⬝ᵥ v + v ⬝ᵥ modeSign U i *ᵥ v) := by
  have he : (lowerOp U i)ᵀ * lowerOp U i = (1+modeSign U i) + (1+modeSign U i) := by
    rw [lowerOp,transpose_sub,rot_t,majB_t,sub_neg_eq_add,add_mul,mul_sub,mul_sub,
      rot_b,rot_sq hu,majB_sq,modeSign]
    abel
  have hx := move ((lowerOp U i)ᵀ) v (lowerOp U i *ᵥ v)
  rw [transpose_transpose] at hx
  rw [← hx]
  rw [mulVec_mulVec,he,add_mulVec,add_mulVec,one_mulVec,dotProduct_add,dotProduct_add,two_mul]

theorem swap_block (h : Eᵀ = E) (F : Fin n → Fin n → Mat (Fin n)) :
    (∑ i, ∑ j, E i j • F j i) = ∑ i, ∑ j, E i j • F i j := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    congrArg (fun c : ℝ => c • F j i) (congrFun (congrFun h j) i)

theorem lower_sum (hu : U * Uᵀ = 1) (h : Eᵀ = E) :
    (∑ i, ∑ j, E i j • ((lowerOp U i)ᵀ * lowerOp U j)) =
      (2:ℝ) • (E.trace • (1:Mat (Fin n)) + ∑ i, ∑ j, E i j • bond U i j) := by
  have ht (i j : Fin n) := congrArg (fun X => E i j • X) (lower_pair hu i j)
  have he := sum_congr (s₁:=univ) rfl fun i _ => sum_congr (s₁:=univ) rfl fun j _ => ht i j
  simp only [smul_add,sum_add_distrib] at he
  rw [swap_block h (fun i j => (lowerOp U i)ᵀ * lowerOp U j)] at he
  have hd : (∑ i, ∑ j, E i j • (if i = j then (4:ℝ) • (1:Mat (Fin n)) else 0)) =
      (4:ℝ) • (E.trace • (1:Mat (Fin n))) := by
    simp only [smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true,← sum_smul,
      Matrix.trace,diag_apply]
    rw [smul_comm]
  rw [hd] at he
  simp only [two_smul,smul_add,sum_add_distrib] at he ⊢
  rw [swap_block h (bond U),show (4:ℝ) = 2+2 by norm_num,add_smul,two_smul] at he
  ext i j
  have hh := congrFun (congrFun he i) j
  simp only [Matrix.add_apply] at hh ⊢
  linarith

variable [NeZero n]

theorem block_rot (hu : U * Uᵀ = 1) (s : ℝ) (i : Fin n) :
    ∑ j, block s U i j • rotated U j =
      majA i - phase s i • majA (Spin.next i) := by
  simp only [block,of_apply,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,rot_inv hu]

theorem free_sum (hu : U * Uᵀ = 1) (s : ℝ) :
    free n s = ∑ i, ∑ j, block s U i j • bond U i j := by
  refine sum_congr rfl fun i _ => ?_
  rw [← block_rot hu]
  simp only [Finset.mul_sum,Matrix.mul_smul,bond]

theorem square (hu : U * Uᵀ = 1) {s : ℝ} (h : (block s U)ᵀ = block s U) :
    (∑ i, ∑ j, block s U i j • ((lowerOp U i)ᵀ * lowerOp U j)) =
      (2:ℝ) • ((block s U).trace • (1:Mat (Fin n)) + free n s) := by
  rw [lower_sum hu h,free_sum hu]

end Cycles.Spin
