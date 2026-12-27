module

public import Cycles.Grid

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.SpaceMix

open Rank Cycles.Path
open Equiv (swap)

variable {L N : ℕ} {s : State L}

def atSite (X : Seats s N) (x : Site L) := univ.filter fun i => X.val i = x

@[simp] theorem at_iff {X : Seats s N} {x : Site L} {i : Fin N} :
    i ∈ atSite X x ↔ X.val i = x := by simp [atSite]

@[simp] theorem at_card (X : Seats s N) (x : Site L) : (atSite X x).card = (s.n x).val :=
  (counting X.val x).symm.trans (X.property x)

def exchange (X : Seats s N) (i j : Fin N) := permute X (swap i j)

theorem exchange_symm (X : Seats s N) (i j : Fin N) : exchange X i j = exchange X j i := by
  rw [exchange,exchange,Equiv.swap_comm]

theorem exchange_exchange (X : Seats s N) (i j : Fin N) :
    exchange (exchange X i j) i j = X :=
  Subtype.ext (funext fun k => congrArg X.val (Equiv.swap_apply_self i j k))

def switch (s : State L) (i j : Fin N) : Equiv.Perm (Seats s N) :=
  ⟨fun X => exchange X i j,fun X => exchange X i j,fun X => exchange_exchange X i j,
    fun X => exchange_exchange X i j⟩

def around (X : Seats s N) (x y : Site L) (F : Fin N → Fin N → ℝ) :=
  ∑ i ∈ atSite X x, ∑ j ∈ atSite X y, F i j

theorem around_symm (X : Seats s N) (x y : Site L) (F : Fin N → Fin N → ℝ) :
    around X x y F = around X y x (fun i j => F j i) := sum_comm

theorem around_congr {X : Seats s N} {x y : Site L} {F G : Fin N → Fin N → ℝ}
    (h : ∀ i, X.val i = x → ∀ j, X.val j = y → F i j = G i j) :
    around X x y F = around X x y G := sum_congr rfl fun i hi =>
  sum_congr rfl fun j hj => h i (at_iff.mp hi) j (at_iff.mp hj)

def increment (v : Seats s N → ℝ) (d : Fin N → ℝ) (X : Seats s N) (i j : Fin N) :=
  v (exchange X i j) - v X + (d i - d j)

def squares (v : Seats s N → ℝ) (d : Fin N → ℝ) (X : Seats s N) (i j : Fin N) :=
  (increment v d X i j)^2

def all (v : Seats s N → ℝ) (X : Seats s N) := ∑ i, ∑ j, squares v 0 X i j
def near (v : Seats s N → ℝ) (X : Seats s N) :=
  ∑ e : Edge L, around X e.1 (tip e) (squares v 0 X)

theorem exchange_perm (X : Seats s N) (p : Perm N) (i j : Fin N) :
    exchange (permute X p) i j = permute X (swap (p i) (p j)*p) := by
  rw [← Swap.commute_swap]
  rfl

theorem change_seat (v : Seats s N → ℝ) (X : Seats s N) (p : Perm N) (i j : Fin N) :
    squares v 0 (permute X p) i j = (v (permute X p) -
      v (permute X (swap (p i) (p j)*p)))^2 := by
  rw [squares,increment,exchange_perm,Pi.zero_apply,Pi.zero_apply,sub_zero,add_zero,sub_sq_comm]

theorem full_eq (X : Seats s N) (v : Seats s N → ℝ) :
    ∑ p, all v (permute X p) = ∑ i, ∑ j, cost (fun p => v (permute X p)) i j := by
  unfold cost
  conv_rhs => arg 2;ext;rw [sum_comm]
  rw [sum_comm (f := fun i p => ∑ j, (v (permute X p) -
    v (permute X (swap i j * p)))^2)]
  refine sum_congr rfl fun p _ => ?_
  unfold all
  refine sum_equiv p (by simp) fun i _ => sum_equiv p (by simp) fun j _ => change_seat v X p i j

theorem near_bound (X : Seats s N) (v : Seats s N → ℝ) (r : Site L → Fin N)
    (hr : ∀ x, X.val (r x) = x) :
    localSum (fun p => v (permute X p)) r ≤ ∑ p, near v (permute X p) := by
  unfold localSum cost near
  rw [sum_comm]
  refine sum_le_sum fun p _ => sum_le_sum fun e _ => ?_
  let Y := permute X p
  let i := p.symm (r e.1)
  let j := p.symm (r (tip e))
  have hi : i ∈ atSite Y e.1 := at_iff.mpr (show X.val (p i) = _ by simp [i,hr])
  have hj : j ∈ atSite Y (tip e) := at_iff.mpr (show X.val (p j) = _ by simp [j,hr])
  have hh : (v (permute X p) - v (permute X (swap (r e.1) (r (tip e))*p)))^2 =
      squares v 0 Y i j := by unfold Y; rw [change_seat];simp [i,j]
  rw [hh]
  exact (single_le_sum (f := squares v 0 Y i) (fun _ _ => sq_nonneg _) hj).trans
    (single_le_sum (f := fun k => ∑ l ∈ atSite Y (tip e), squares v 0 Y k l)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hi)

theorem comparison (hN : number s = N) (hn : ∀ x, 0 < (s.n x).val) (v : Seats s N → ℝ) :
    ∑ X, all v X ≤ 70560*(period L:ℝ)^2 * volume L * ∑ X, near v X := by
  obtain ⟨X⟩ := seats_nonempty hN
  have he (x : Site L) : ∃ i, X.val i = x := by
    obtain ⟨i,hi⟩ := card_pos.mp ((at_card X x).symm ▸ hn x : 0 < (atSite X x).card)
    exact ⟨i,at_iff.mp hi⟩
  choose r hr using he
  have ht := (lift_all r X v hr).trans
    (mul_le_mul_of_nonneg_left (near_bound X v r hr) (by positivity))
  rw [← full_eq,sum_seam,sum_seam] at ht
  simp only [nsmul_eq_mul,← mul_sum] at ht
  rw [mul_left_comm _ (multiplicity s:ℝ)] at ht
  exact le_of_mul_le_mul_left ht (Nat.cast_pos.mpr (mult_pos s))

end Cycles.SpaceMix
