module

public import Cycles.FreeGap
public import Cycles.Walsh
public import Cycles.Modes

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix RForm
variable {n : ℕ} [NeZero n]

def both (i : Fin n) (x : Space (Fin n)) := turn (next i) (turn i x)
def cutSign (i : Fin n) (x : Space (Fin n)) :=
  if i.val + 1 = n then ∏ j, sign (both i x j) else 1

theorem cut_abs (i : Fin n) (x : Space (Fin n)) : |cutSign i x| = 1 := by
  unfold cutSign
  split <;> simp [Finset.abs_prod]

theorem free_term (i : Fin n) :
    majB i * (majA i - phase (-1) i • majA (next i)) =
    -(if i.val + 1 = n then zed i * zed (next i) * parity (Fin n) + ex i
      else zed i * zed (next i) + ex i) := by
  rw [mul_sub,ba_eq,Matrix.mul_smul,phase]
  split
  · rename_i h
    rw [ba_seam h (by rw [next_val,ite_eq_left h]),neg_one_smul,neg_neg];abel
  rename_i h
  rw [ba_next (j:=next i) (by rw [next_val,ite_eq_right h]),one_smul];abel

theorem dual_free (v : Vec (Fin n)) (x : Space (Fin n)) :
    (had _ *ᵥ (free n (-1) *ᵥ v)) x =
      -∑ i, (cutSign i x * (had _ *ᵥ v) (both i x) + sign (x i) * (had _ *ᵥ v) x) := by
  simp only [free,free_term,sum_mulVec,mulVec_sum,Finset.sum_apply,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold cutSign both
  split <;> simp only [neg_mulVec,mulVec_neg,add_mulVec,mulVec_add,Pi.neg_apply,Pi.add_apply,
    ← mulVec_mulVec,dual_x,dual_z,parity,dual_mask,one_mul]

theorem dual_lower {e : ℝ} (h : ∀ v, e * (v ⬝ᵥ v) ≤ v ⬝ᵥ ringH n *ᵥ v) (y : Vec (Fin n)) :
    e * (y ⬝ᵥ y) ≤ ∑ x, y x * (-∑ i, (y (both i x) + sign (x i) * y x)) := by
  let d := (2:ℝ)^n
  let v := had (Fin n) *ᵥ y
  have hv : had _ *ᵥ v = d • y := by
    rw [show v = had _ *ᵥ y from rfl,mulVec_mulVec,had_sq,smul_mulVec,one_mulVec,Fintype.card_fin]
  have he : had _ *ᵥ (ringH n *ᵥ v) = d • (fun x => -∑ i, (y (both i x) + sign (x i) * y x)) := by
    funext x
    rw [ringH,dual_ring,hv]
    simp only [Pi.smul_apply,smul_eq_mul,mul_neg,mul_sum,both]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    ring
  have hd : 0 < d := by unfold d;positivity
  have ht : e * ((had _ *ᵥ v) ⬝ᵥ (had _ *ᵥ v)) ≤
      (had _ *ᵥ v) ⬝ᵥ (had _ *ᵥ (ringH n *ᵥ v)) := by
    rw [had_norm v v,had_norm v (ringH n *ᵥ v),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h v) (by positivity)
  rw [he,hv,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul] at ht
  simp only [smul_eq_mul] at ht
  rw [mul_left_comm e,mul_left_comm e] at ht
  exact (mul_le_mul_iff_right₀ hd).mp ((mul_le_mul_iff_right₀ hd).mp ht)

theorem cut_comparison {e : ℝ} (h : ∀ v, e * (v ⬝ᵥ v) ≤ v ⬝ᵥ ringH n *ᵥ v)
    (v : Vec (Fin n)) : e * (v ⬝ᵥ v) ≤ v ⬝ᵥ free n (-1) *ᵥ v := by
  let y := had (Fin n) *ᵥ v
  have hv : (fun x => |y x|) ⬝ᵥ (fun x => |y x|) = y ⬝ᵥ y := by simp [dotProduct,← sq]
  have hq := dual_lower h (fun x => |y x|)
  rw [hv] at hq
  have hh : e * (y ⬝ᵥ y) ≤ y ⬝ᵥ (had _ *ᵥ (free n (-1) *ᵥ v)) := by
    refine hq.trans (sum_le_sum fun x _ => ?_)
    rw [dual_free,mul_neg,mul_neg,Finset.mul_sum,Finset.mul_sum]
    apply neg_le_neg
    refine sum_le_sum fun i _ => ?_
    change y x * (cutSign i x * y (both i x) + sign (x i) * y x) ≤ _
    rw [mul_add,mul_add,mul_left_comm (y x) (sign (x i)),
      mul_left_comm |y x| (sign (x i)),← sq,← sq, sq_abs]
    apply add_le_add_left
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul,cut_abs,one_mul]
  unfold y at hh
  rw [had_norm,had_norm,mul_left_comm e] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^Fintype.card (Fin n))).mp hh

theorem base_upper {e : ℝ} (h : ∀ v, e * (v ⬝ᵥ v) ≤ v ⬝ᵥ ringH n *ᵥ v) : e ≤ base n := by
  obtain ⟨P,_,ht,_,hp,_⟩ := vacuum_anti n
  have hn : ∃ u, P *ᵥ u ≠ 0 := by
    by_contra! hh
    have h0 : P = 0 := mulVec_injective (by funext u; rw [hh,zero_mulVec])
    rw [h0,trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨u,hu⟩ := hn
  have he := cut_comparison h (P *ᵥ u)
  rw [mulVec_mulVec,hp,smul_mulVec,dotProduct_smul,smul_eq_mul] at he
  exact (mul_le_mul_iff_left₀ (sq_pos hu)).mp he

end Cycles.Spin
