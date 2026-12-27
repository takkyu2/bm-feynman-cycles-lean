module

public import Cycles.Car

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

def strand (A : Fin n → Mat (Fin n)) : {k : ℕ} → (Fin k → Fin n) → Mat (Fin n)
  | 0, _ => 1
  | _+1, f => A (f 0) * strand A (f ∘ Fin.succ)

theorem strand_zero (A : Fin n → Mat (Fin n)) (f : Fin 0 → Fin n) : strand A f = 1 := rfl
theorem strand_succ (A : Fin n → Mat (Fin n)) (f : Fin (k+1) → Fin n) :
    strand A f = A (f 0) * strand A (f ∘ Fin.succ) := rfl

theorem untouched (h : lowerOp U i *ᵥ u = 0) (f : Fin k → Fin n) (hf : ∀ j, i ≠ f j) :
    lowerOp U i *ᵥ (strand majB f *ᵥ u) = 0 := by
  induction k with
  | zero => rw [strand_zero,one_mulVec,h]
  | succ k ih =>
    have he := lower_b U i (f 0)
    rw [ite_eq_right (hf _)] at he
    rw [strand_succ,← mulVec_mulVec,mulVec_mulVec,eq_neg_of_add_eq_zero_left he,
      neg_mulVec,← mulVec_mulVec,ih (f ∘ Fin.succ) (fun j => hf j.succ),mulVec_zero,neg_zero]

theorem strand_delete (A : Fin n → Mat (Fin n)) (f : Fin (k+2) → Fin n) (j : Fin (k+1)) :
    strand A (f ∘ j.succ.succAbove) =
      A (f 0) * strand A ((f ∘ Fin.succ) ∘ j.succAbove) := by
  rw [strand_succ,Function.comp_apply,Fin.succ_succAbove_zero]
  congr 2; funext i; simp only [Function.comp_apply,Fin.succ_succAbove_succ]

theorem lower_strand (h : lowerOp U i *ᵥ u = 0) (f : Fin (k+1) → Fin n) :
    lowerOp U i *ᵥ (strand majA f *ᵥ u) =
    ∑ j : Fin (k+1), ((-1:ℝ)^j.val * (2*U i (f j))) • (strand majA (f ∘ j.succAbove) *ᵥ u) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one,strand_succ,strand_zero,strand_zero,mul_one,one_mulVec,
      mulVec_mulVec,eq_sub_of_add_eq (lower_a _ _ _),sub_mulVec,smul_mulVec,one_mulVec,
      ← mulVec_mulVec,h,mulVec_zero,sub_zero,Fin.val_zero,pow_zero,one_mul]
  | succ k ih =>
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,strand_succ,
      ← mulVec_mulVec,mulVec_mulVec,eq_sub_of_add_eq (lower_a _ _ _),sub_mulVec,smul_mulVec,
      one_mulVec,← mulVec_mulVec,ih]
    simp only [Fin.val_succ,pow_succ,mul_neg_one,neg_mul,neg_smul,sum_neg_distrib,strand_delete,
      ← mulVec_mulVec,Matrix.mulVec_sum,mulVec_smul,Function.comp_apply,sub_eq_add_neg]

theorem wick (hU : ∀ i, lowerOp U i *ᵥ u = 0) (hu : u ⬝ᵥ u = 1)
    (f g : Fin k → Fin n) (hf : Function.Injective f) :
    (strand majB f *ᵥ u) ⬝ᵥ (strand majA g *ᵥ u) = (U.submatrix f g).det := by
  induction k with
  | zero => rw [strand_zero,strand_zero,one_mulVec,hu,det_isEmpty]
  | succ k ih =>
    have h := adj_raise (untouched (hU (f 0)) (f ∘ Fin.succ)
      (fun j he => Fin.succ_ne_zero j (hf he).symm))
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [strand_succ,← mulVec_mulVec,← smul_eq_mul,← smul_dotProduct,← h,← move,
      lower_strand (hU _) g,dotProduct_sum,det_succ_row_zero,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul,smul_eq_mul,ih _ _ (hf.comp (Fin.succ_injective k)),submatrix_submatrix,
      submatrix_apply]
    ring

end Cycles.Spin
