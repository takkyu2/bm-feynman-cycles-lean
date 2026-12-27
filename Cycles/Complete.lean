module

public import Cycles.Modes
public import Cycles.Swap

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Equiv (swap)
open Rank RForm

variable {N : ℕ} {f : Fn N} {S D : Names N} {i j : Fin N} {W : Submodule ℝ (Fn N)}

open Matrix

def shift (p : Perm N) : Matrix (Perm N) (Perm N) ℝ :=
  of fun x y => if x * p = y then 1 else 0

theorem shift_apply (p : Perm N) (f : Fn N) : shift p *ᵥ f = tr p f := by
  funext x
  simp [shift,mulVec,dotProduct,ite_mul,tr]

theorem shift_swap (i j : Fin N) : (shift (swap i j))ᵀ = shift (swap i j) := by
  ext x y
  have h (x y : Perm N) (h : x * swap i j = y) : y * swap i j = x := by
    rw [← h,mul_assoc,cancel_swap,mul_one]
  simp only [transpose_apply,shift,of_apply]
  simp only [show y * swap i j = x ↔ x * swap i j = y from ⟨h _ _,h _ _⟩]

def Q (N : ℕ) : Matrix (Perm N) (Perm N) ℝ := ∑ i : Fin N, ∑ j : Fin N, (1 - shift (swap i j))

theorem Q_symm (N : ℕ) : (Q N)ᵀ = Q N := by
  simp only [Q,transpose_sum,transpose_sub,transpose_one,shift_swap]

theorem Q_form (f : Fn N) : f ⬝ᵥ Q N *ᵥ f = energy univ f := by
  simp only [Q,sum_mulVec,sub_mulVec,one_mulVec,shift_apply,dotProduct_sum,dotProduct_sub,
    energy,edge]

theorem Q_nn {d : Fn N} {U : Matrix (Perm N) (Perm N) ℝ}
    (hu : Frame (Q N) U d) (x : Perm N) : 0 ≤ d x := by
  have hh := energy_nn univ (U.col x)
  rw [← Q_form,hu.eigen,dotProduct_smul,smul_eq_mul,hu.unit,mul_one] at hh
  exact hh

end Cycles.Swap
