module

public import Cycles.Reversal

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.SpaceMix

open Rank Cycles.Path
open Equiv (swap)

variable {L N : ℕ} {s : State L}

variable {t : State L} {b : Bit L} {i j : Fin N}

theorem pair_move (X : Seats s N) (h : Hop s t b) (hi : X.val i = dep s b)
    (hj : X.val j = arr s b) :
    moves ⟨s,exchange X i j⟩ ⟨t,route X h i hi⟩ b j := by
  refine ⟨h,(swap_positions X i j).2.trans hi,?_⟩
  funext k
  change Function.update X.val i (arr s b) k =
    Function.update (fun a => X.val (swap i j a)) j (arr s b) k
  have hn : j ≠ i := fun e => distinct _ _ (hj.symm.trans (e ▸ hi))
  by_cases he : k = i
  · subst k;rw [Function.update_self,Function.update_of_ne hn.symm,Equiv.swap_apply_left,hj]
  by_cases he' : k = j
  · subst k;rw [Function.update_self,Function.update_of_ne hn,hj]
  rw [Function.update_of_ne he,Function.update_of_ne he',Equiv.swap_apply_of_ne_of_ne he he']

def point (b : Bit L) (v : Seats s N → ℝ) (w : Seats t N → ℝ) (d : Fin N → ℝ)
    (X : Seats s N) (i : Fin N) :=
  ∑ Y, rate ⟨s,X⟩ ⟨t,Y⟩ (some (b,i)) * (w Y - v X + d i)^2

def step (b : Bit L) (v : Seats s N → ℝ) (w : Seats t N → ℝ) (d : Fin N → ℝ) :=
  ∑ X, ∑ i, point b v w d X i

variable (v : Seats s N → ℝ) (w : Seats t N → ℝ) (d : Fin N → ℝ)

theorem point_nn (b : Bit L) (X : Seats s N) (i : Fin N) : 0 ≤ point b v w d X i :=
  sum_nonneg fun _ _ => mul_nonneg (rate_nonneg _ _ _) (sq_nonneg _)

theorem step_nn (b : Bit L) : 0 ≤ step b v w d :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => point_nn _ _ _ _ _ _

theorem point_bound {X : Seats s N} {Y : Seats t N} (h : moves ⟨s,X⟩ ⟨t,Y⟩ b i) :
    (w Y - v X + d i)^2 ≤ 21 * point b v w d X i := by
  have hn : (0:ℝ) < (s.n (dep s b)).val := Nat.cast_pos.mpr (departure h.1)
  have hl : ((s.n (dep s b)).val:ℝ) ≤ 21 := by
    exact_mod_cast (show (s.n (dep s b)).val ≤ 21 by omega)
  have he := single_le_sum (s := univ)
    (f := fun Z : Seats t N => rate ⟨s,X⟩ ⟨t,Z⟩ (some (b,i)) * (w Z - v X + d i)^2)
    (fun _ _ => mul_nonneg (rate_nonneg _ _ _) (sq_nonneg _)) (mem_univ Y)
  rw [rate,ite_eq_left h] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 21))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (by
    rw [← div_eq_mul_inv];exact (one_le_div hn).mpr hl)

theorem pair_bound (X : Seats s N) (h : Hop s t b) (hi : X.val i = dep s b)
    (hj : X.val j = arr s b) :
    squares v d X i j ≤ 42*(point b v w d X i + point b v w d (exchange X i j) j) := by
  let Y := route X h i hi
  have ha := point_bound v w d ((route_unique h hi).mpr (rfl : Y = _))
  have hb := point_bound v w d (pair_move X h hi hj)
  change (w Y - _ + _)^2 ≤ _ at hb
  rw [squares,increment]
  linarith only [ha,hb,sq_nonneg ((w Y - v X + d i) + (w Y - v (exchange X i j) + d j))]

theorem point_sum (b : Bit L) :
    ∑ X, around X (dep s b) (arr s b) (fun i _ => point b v w d X i) ≤ 21 * step b v w d := by
  rw [step,Finset.mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [around_const]
  exact mul_le_mul (by exact_mod_cast (show (s.n (arr s b)).val ≤ 21 by omega))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => point_nn _ _ _ _ _ _)
    (sum_nonneg fun _ _ => point_nn _ _ _ _ _ _) (by norm_num)

theorem two_step (h : Hop s t b) :
    ∑ X, around X (dep s b) (arr s b) (squares v d X) ≤ 1764 * step b v w d := by
  let F := fun X i (_ : Fin N) => point b v w d X i
  have hr := around_flip (dep s b) (arr s b) F
  have hl := point_sum v w d b
  let G := fun X i j => 42*(point b v w d X i + point b v w d (exchange X i j) j)
  refine le_trans (b := ∑ X, around X (dep s b) (arr s b) (G X)) ?_ ?_
  · exact sum_le_sum fun X _ => sum_le_sum fun i hi => sum_le_sum fun j hj =>
      pair_bound v w d X h (at_iff.mp hi) (at_iff.mp hj)
  simp only [around,F,G,← Finset.mul_sum,sum_add_distrib] at hr hl ⊢
  linarith only [hr,hl]

end Cycles.SpaceMix
