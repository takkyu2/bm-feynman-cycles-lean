module

public import Cycles.Placement
public import Cycles.Bose

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.SpaceMix

open Rank Cycles.Path
open Equiv (swap)

variable {L N : ℕ} {s : State L}

theorem swap_positions (X : Seats s N) (i j : Fin N) :
    (exchange X i j).val i = X.val j ∧ (exchange X i j).val j = X.val i :=
  ⟨congrArg X.val (Equiv.swap_apply_left i j),congrArg X.val (Equiv.swap_apply_right i j)⟩

theorem around_flip (x y : Site L) (F : Seats s N → Fin N → Fin N → ℝ) :
    (∑ X, around X x y (fun i j => F (exchange X i j) j i)) =
    ∑ X, around X x y (F X) := by
  have h (i j : Fin N) :
      ∑ X : Seats s N, (if X.val i = x then if X.val j = y then F (exchange X i j) j i else 0 else 0) =
      ∑ X : Seats s N, (if X.val j = x then if X.val i = y then F X j i else 0 else 0) := by
    refine sum_equiv (switch s i j) (by simp) fun X _ => ?_
    simp only [show switch s i j X = exchange X i j from rfl,
      (swap_positions X i j).1,(swap_positions X i j).2]
  have he (F : Seats s N → Fin N → Fin N → ℝ) :
      ∑ X, around X x y (F X) =
        ∑ i, ∑ j, ∑ X : Seats s N, if X.val i = x then if X.val j = y then F X i j else 0 else 0 := by
    unfold around atSite
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : X.val i = x <;> simp [hx]
  rw [he,he]
  simp_rw [h]
  exact sum_comm

theorem around_const (X : Seats s N) (x y : Site L) (F : Fin N → ℝ) :
    around X x y (fun i _ => F i) = (s.n y).val * ∑ i ∈ atSite X x, F i := by
  simp only [around,sum_const,at_card,nsmul_eq_mul,Finset.mul_sum]

theorem around_one (X : Seats s N) (x y : Site L) (d : Fin N → ℝ) :
    around X x y (squares (fun _ => 0) d X) =
      ∑ i ∈ atSite X x, ∑ j ∈ atSite X y, (d i-d j)^2 := by simp [around,squares,increment]

theorem reverse (X : Seats s N) (x y : Site L) (v : Seats s N → ℝ) (d : Fin N → ℝ) :
    around X x y (squares v d X) = around X y x (squares v (-d) X) := by
  rw [around_symm]
  refine around_congr fun i _ j _ => ?_
  simp only [squares,increment,exchange_symm X j i,Pi.neg_apply,neg_sub_neg]

theorem reverse_zero (X : Seats s N) (x y : Site L) (v : Seats s N → ℝ) :
    around X x y (squares v 0 X) = around X y x (squares v 0 X) := by
  simpa only [neg_zero] using reverse X x y v 0

theorem reverse_linear (X : Seats s N) (x y : Site L) (v : Seats s N → ℝ) (d : Fin N → ℝ) :
    around X x y (fun i j => (d i - d j) * v X) =
    (((s.n y).val:ℝ) * ∑ i ∈ atSite X x, d i - (s.n x).val * ∑ i ∈ atSite X y, d i) * v X := by
  have h : around X x y (fun _ j => d j) = (s.n x).val * ∑ i ∈ atSite X y, d i := by
    rw [around_symm,around_const]
  rw [← around_const,← h]
  simp only [around,sub_mul,sum_sub_distrib,sum_mul]

theorem reverse_grad (x y : Site L) (v : Seats s N → ℝ) (d : Fin N → ℝ) :
    (∑ X, around X x y (fun i j => (d i - d j) * (v (exchange X i j) - v X))) =
    -2 * ∑ X, around X x y (fun i j => (d i - d j) * v X) := by
  have h := around_flip x y (fun X i j => (d i - d j) * v X)
  have he (X : Seats s N) (i j : Fin N) :
      (d i - d j) * (v (exchange X i j) - v X) =
        - ((d j - d i) * v (exchange X i j)) - (d i - d j) * v X := by ring
  simp only [around,he,sum_neg_distrib,sum_sub_distrib] at h ⊢
  rw [h];ring

end Cycles.SpaceMix
