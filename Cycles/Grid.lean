module

public import Cycles.Distance

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.SpaceMix

open Rank Cycles.Path
open Equiv (swap)

variable {L N : ℕ} {s : State L}

variable (f : Perm N → ℝ) (r : Site L → Fin N)

def shiftSum (d : Site L) := ∑ x, cost f (r x) (r (x+d))

theorem shiftSum_nn (d : Site L) : 0 ≤ shiftSum f r d :=
  sum_nonneg fun _ _ => cost_nn _ _ _

theorem shiftSum_add (d e : Site L) (t : ℝ) (ht : 0 ≤ t) :
    t * shiftSum f r (d+e) ≤
      (t+1)*shiftSum f r d + 4*(t+1)*t*shiftSum f r e := by
  unfold shiftSum
  rw [← Box.translate d (fun x => cost f (r x) (r (x+e))),mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [← add_assoc x d e];exact triangle _ _ _ _ _ ht

theorem shiftSum_line (d : Site L) (m : ℕ) :
    shiftSum f r (m • d) ≤ 4*(m:ℝ)^2 * shiftSum f r d := by
  induction m with
  | zero =>
    have hk (k : Fin N) : cost f k k = 0 := by
      rw [cost,show swap k k = (1 : Perm N) from Equiv.swap_self k];simp
    simp [shiftSum,hk]
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      norm_num
      linarith only [shiftSum_nn f r d]
    have ht : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [succ_nsmul,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ ht
    have ha := shiftSum_add f r (m • d) d _ ht.le
    linarith only [ha,mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ (m:ℝ)+1 by positivity)]

theorem coordinates (d : Site L) :
    d.1.val • axis (L := L) false + d.2.val • axis (L := L) true = d := by
  ext <;> simp [axis,nsmul_eq_mul]

def localSum := ∑ e : Edge L, cost f (r e.1) (r (tip e))

theorem shiftSum_axis (a : Bool) : shiftSum f r (axis a) ≤ localSum f r := by
  rw [localSum,Fintype.sum_prod_type]
  exact sum_le_sum fun x _ =>
    single_le_sum (f := fun b => cost f (r x) (r (tip (x,b)))) (fun _ _ => cost_nn _ _ _)
      (mem_univ a)

theorem shiftSum_bound (d : Site L) :
    shiftSum f r d ≤ 40*(period L:ℝ)^2 * localSum f r := by
  have h (m : ℕ) (hm : m < L+5) (a : Bool) :
      shiftSum f r (m • axis a) ≤ 4*(period L:ℝ)^2 * localSum f r := by
    have he : (m:ℝ) ≤ period L := Nat.cast_le.mpr hm.le
    refine (shiftSum_line f r (axis a) m).trans (mul_le_mul ?_ (shiftSum_axis f r a)
      (shiftSum_nn _ _ _) (by positivity))
    gcongr
  have ha := shiftSum_add f r (d.1.val • axis false) (d.2.val • axis true) 1 zero_le_one
  rw [coordinates] at ha
  linarith only [ha,h _ (ZMod.val_lt d.1) false,h _ (ZMod.val_lt d.2) true]

theorem all_sites :
    ∑ x, ∑ y, cost f (r x) (r y) ≤
      (volume L:ℝ) * (40*(period L:ℝ)^2 * localSum f r) := by
  calc
    _ = ∑ d, shiftSum f r d := by
      unfold shiftSum
      rw [sum_comm (f := fun d x => cost f (r x) (r (x+d)))]
      exact sum_congr rfl fun x _ =>
        (Equiv.sum_comp (Equiv.addLeft x) fun y => cost f (r x) (r y)).symm
    _ ≤ _ := by
      refine (sum_le_sum fun d _ => shiftSum_bound f r d).trans_eq ?_
      rw [sum_const,card_univ,card_site,nsmul_eq_mul]

theorem lift_sum (X : Seats s N) (g : Site L → ℝ) :
    ∑ i, g (X.val i) = ∑ x, ((s.n x).val : ℝ) * g x := by
  rw [← sum_fiberwise_of_maps_to (g := X.val) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => g x) (fun i hi => by rw [(mem_filter.mp hi).2]),
    sum_const,← counting,X.property,nsmul_eq_mul]

theorem lift_bound (X : Seats s N) (g : Site L → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ i, g (X.val i) ≤ 21 * ∑ x, g x := by
  rw [lift_sum,mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show (s.n x).val ≤ 21 by omega)) (hg x)

theorem lift_two (X : Seats s N) (g : Site L → Site L → ℝ) (hg : ∀ x y, 0 ≤ g x y) :
    ∑ i, ∑ j, g (X.val i) (X.val j) ≤ 21 * (21 * ∑ x, ∑ y, g x y) := by
  refine (lift_bound X (fun x => ∑ j, g x (X.val j))
    (fun _ => sum_nonneg fun _ _ => hg _ _)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => lift_bound X _ (hg _)

theorem lift_all (X : Seats s N) (v : Seats s N → ℝ)
    (hr : ∀ x, X.val (r x) = x) :
    ∑ i, ∑ j, cost (fun p => v (permute X p)) i j ≤
      70560*(period L:ℝ)^2 * volume L * localSum (fun p => v (permute X p)) r := by
  let F := fun p => v (permute X p)
  calc
    _ ≤ ∑ i, ∑ j, 4 * cost F (r (X.val i)) (r (X.val j)) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => replace_both X v (hr _) (hr _)
    _ = 4 * ∑ i, ∑ j, cost F (r (X.val i)) (r (X.val j)) := by simp only [mul_sum]
    _ ≤ 4 * (21 * (21 * ∑ x, ∑ y, cost F (r x) (r y))) := mul_le_mul_of_nonneg_left
      (lift_two X (fun x y => cost F (r x) (r y)) (fun _ _ => cost_nn _ _ _)) (by norm_num)
    _ ≤ _ := by
      change _ ≤ 70560*(period L:ℝ)^2 * volume L * localSum F r
      linarith only [all_sites F r]

end Cycles.SpaceMix
