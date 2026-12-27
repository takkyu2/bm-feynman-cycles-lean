module

public import Cycles.RankOne
public import Cycles.Statement

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Equiv (swap)
open Rank RForm
abbrev Fn (N : ℕ) := Perm N → ℝ
abbrev Names (N : ℕ) := Finset (Fin N)

variable {N : ℕ} {f : Fn N} {S D : Names N} {i j : Fin N}

def tr (p : Perm N) (f : Fn N) : Fn N := fun x => f (x*p)

theorem tr_mul (p q : Perm N) (f : Fn N) : tr p (tr q f) = tr (p*q) f :=
  funext fun _ => congrArg f (mul_assoc _ _ _)

@[simp] theorem tr_one (f : Fn N) : tr 1 f = f := by funext x;simp [tr]
@[simp] theorem tr_zero (p : Perm N) : tr p 0 = 0 := rfl

theorem tr_add (p : Perm N) (f g : Fn N) : tr p (f+g) = tr p f + tr p g := rfl
theorem tr_sub (p : Perm N) (f g : Fn N) : tr p (f-g) = tr p f - tr p g := rfl
theorem tr_smul (p : Perm N) (x : ℝ) (f : Fn N) : tr p (x • f) = x • tr p f := rfl

theorem tr_sum {α : Type} (p : Perm N) (S : Finset α) (f : α → Fn N) :
    tr p (∑ i ∈ S, f i) = ∑ i ∈ S, tr p (f i) := by
  funext x;simp only [tr,Finset.sum_apply]

theorem tr_iso (p : Perm N) (f g : Fn N) : tr p f ⬝ᵥ tr p g = f ⬝ᵥ g :=
  Equiv.sum_comp (Equiv.mulRight p) (fun i => f i*g i)

theorem cancel_swap (i j : Fin N) : (swap i j : Perm N) * swap i j = 1 :=
  Equiv.ext fun _ => Equiv.swap_apply_self _ _ _

theorem commute_swap (p : Perm N) (i j : Fin N) :
    p * swap i j = swap (p i) (p j) * p := by
  ext x
  by_cases h : x = i
  · subst x;simp
  by_cases k : x = j
  · subst x;simp
  simp [Equiv.swap_apply_def,h,k]

theorem conjugate (p : Perm N) (i j : Fin N) (f : Fn N) :
    tr p (tr (swap i j) f) = tr (swap (p i) (p j)) (tr p f) := by
  rw [tr_mul,tr_mul,commute_swap]

theorem transposition (i j : Fin N) (f g : Fn N) :
    tr (swap i j) f ⬝ᵥ g = f ⬝ᵥ tr (swap i j) g := by
  rw [← tr_iso (swap i j) f,tr_mul,cancel_swap,tr_one]

theorem preserves (hi : i ∈ S) (hj : j ∈ S) (k : Fin N) :
    swap i j k ∈ S ↔ k ∈ S := by
  rw [Equiv.swap_apply_def]
  split_ifs with ha hb
  · subst k;exact iff_of_true hj hi
  · subst k;exact iff_of_true hi hj
  rfl

def edge (f : Fn N) (i j : Fin N) := f ⬝ᵥ f - f ⬝ᵥ tr (swap i j) f
def energy (S : Names N) (f : Fn N) := ∑ i ∈ S, ∑ j ∈ S, edge f i j

theorem edge_identity (f : Fn N) (i j : Fin N) :
    2*edge f i j = (f - tr (swap i j) f) ⬝ᵥ (f - tr (swap i j) f) := by
  rw [edge,sub_dotProduct,dotProduct_sub,dotProduct_sub,tr_iso,transposition];ring

theorem edge_nn (f : Fn N) (i j : Fin N) : 0 ≤ edge f i j := by
  linarith only [edge_identity f i j,sq_nn (f - tr (swap i j) f)]

theorem edge_self (f : Fn N) (i : Fin N) : edge f i i = 0 := by
  rw [edge,show swap i i = (1:Perm N) from Equiv.swap_self i,tr_one,sub_self]

theorem edge_symm (f : Fn N) (i j : Fin N) : edge f i j = edge f j i := by
  rw [edge,edge,Equiv.swap_comm]

theorem edge_action (f : Fn N) (p : Perm N) (i j : Fin N) :
    edge (tr p f) (p i) (p j) = edge f i j := by
  rw [edge,edge,← conjugate,tr_iso,tr_iso]

theorem energy_invariant (f : Fn N) {p : Perm N} (h : ∀ i, p i ∈ S ↔ i ∈ S) :
    energy S (tr p f) = energy S f := by
  symm
  refine sum_equiv p (fun i => (h i).symm) fun i _ => sum_equiv p (fun j => (h j).symm) ?_
  exact fun j _ => (edge_action f p i j).symm

theorem energy_nn (S : Names N) (f : Fn N) : 0 ≤ energy S f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nn _ _ _

def Stable (S : Names N) (W : Submodule ℝ (Fn N)) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ f ∈ W, tr (swap i j) f ∈ W

def Fixed (D : Names N) (f : Fn N) := ∀ i ∈ D, ∀ j ∈ D, tr (swap i j) f = f

end Cycles.Swap
