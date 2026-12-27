module

public import Cycles.TwoHop

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.SpaceMix

open Rank Cycles.Path
open Equiv (swap)

variable {L N : ℕ} {s : State L}

variable (v : Seats s N → ℝ) (d : Fin N → ℝ)

def mass (s : State L) (x : Site L) : ℝ := (s.n x).val
def chargeMean (X : Seats s N) (d : Fin N → ℝ) (x : Site L) :=
  (∑ i ∈ atSite X x, d i) / mass s x

def current (v : Seats s N → ℝ) (d : Fin N → ℝ) (x y : Site L) :=
  ∑ X, around X x y (fun i j => (d i - d j) * (v (exchange X i j) - v X))
def flow (v : Seats s N → ℝ) (d : Fin N → ℝ) (x y : Site L) :=
  ∑ X, around X x y (squares v d X)

theorem flow_nn (x y : Site L) : 0 ≤ flow v d x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem flow_test (x y : Site L) :
    flow (fun _ : Seats s N => 0) d x y + 2*current v d x y ≤ flow v d x y := by
  simp only [flow,current,around,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun X _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [squares,increment,squares,increment]
  nlinarith [sq_nonneg (v (exchange X i j) - v X)]

theorem current_sum (hn : ∀ x, 0 < (s.n x).val) (a : Bool) :
    ∑ x, current v d x (x+axis a) / (mass s x * mass s (x+axis a)) = 0 := by
  have he (x y : Site L) : current v d x y / (mass s x * mass s y) =
      -2 * ∑ X, (chargeMean X d x - chargeMean X d y) * v X := by
    rw [current,reverse_grad,mul_div_assoc,sum_div]
    congr 1
    refine sum_congr rfl fun X _ => ?_
    rw [reverse_linear,chargeMean,chargeMean]
    have hx : (0:ℝ) < mass s x := Nat.cast_pos.mpr (hn x)
    have hy : (0:ℝ) < mass s y := Nat.cast_pos.mpr (hn y)
    change ((mass s y * _ - mass s x * _) * _) / _ = _
    field_simp
  simp_rw [he]
  rw [← Finset.mul_sum,sum_comm]
  have hz (X : Seats s N) : ∑ x, (chargeMean X d x - chargeMean X d (x+axis a)) * v X = 0 := by
    rw [← sum_mul,sum_sub_distrib,Box.translate,sub_self,zero_mul]
  simp [hz]

theorem flow_min (hn : ∀ x, 0 < (s.n x).val) (a : Bool) :
    (∑ x, flow (fun _ : Seats s N => 0) d x (x+axis a)) / 441 ≤
      ∑ x, flow v d x (x+axis a) := by
  have hm (x y : Site L) : 1 ≤ mass s x * mass s y ∧ mass s x * mass s y ≤ 441 := by
    unfold mass
    constructor
    · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn x) (by exact_mod_cast hn y)
    have h (z : Site L) : ((s.n z).val:ℝ) ≤ 21 := by
      exact_mod_cast (show (s.n z).val ≤ 21 by omega)
    exact (mul_le_mul (h x) (h y) (by positivity) (by norm_num)).trans (by norm_num)
  rw [sum_div,← add_zero (∑ _, _)]
  conv_lhs => rhs;rw [← mul_zero (2:ℝ),← current_sum v d hn a,Finset.mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  let y := x + axis a
  have hp : 0 < mass s x * mass s y := lt_of_lt_of_le zero_lt_one (hm x y).1
  refine le_trans (add_le_add_left (div_le_div_of_nonneg_left (flow_nn _ _ _ _) hp (hm x y).2) _) ?_
  rw [← mul_div_assoc,← add_div]
  exact (div_le_div_of_nonneg_right (flow_test _ _ _ _) hp.le).trans
    (div_le_self (flow_nn _ _ _ _) (hm x y).1)

def tag (k : Fin N) : Fin N → ℝ := Pi.single k 1

theorem tag_row (hn : ∀ x, 0 < (s.n x).val) (a : Bool) (k : Fin N) (X : Seats s N) :
    1 ≤ ∑ x, around X x (x+axis a) (squares (fun _ => 0) (tag k) X) := by
  let x := X.val k
  let y := x + axis a
  have hk : k ∈ atSite X x := at_iff.mpr rfl
  obtain ⟨j,hj⟩ := card_pos.mp ((at_card X y).symm ▸ hn y : 0 < (atSite X y).card)
  have hne : j ≠ k := by
    intro he
    subst j
    exact tip_ne (x,a) (at_iff.mp hj).symm
  let F := squares (fun _ => 0) (tag k) X
  have he : F k j = 1 := by simp [F,squares,increment,tag,hne]
  have hp (i j : Fin N) : 0 ≤ F i j := sq_nonneg _
  rw [← he]
  refine le_trans ?_ (single_le_sum (f := fun z => around X z (z+axis a) F)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _) (mem_univ x))
  exact (single_le_sum (f := F k) (fun _ _ => hp _ _) hj).trans
    (single_le_sum (f := fun i => ∑ j ∈ atSite X y, F i j)
      (fun _ _ => sum_nonneg fun _ _ => hp _ _) hk)

theorem tag_bound (hn : ∀ x, 0 < (s.n x).val) (a : Bool) (k : Fin N) :
    (ways s N:ℝ) / 441 ≤ ∑ x, flow v (tag k) x (x+axis a) := by
  apply le_trans _ (flow_min v (tag k) hn a)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold flow
  rw [sum_comm]
  simpa only [ways,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s := univ) (fun X _ => tag_row hn a k X))

end Cycles.SpaceMix
