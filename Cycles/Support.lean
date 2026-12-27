module

public import Cycles.Polynomial

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

variable {A C : Mat (Fin n)} {r b : ℕ} {w : ℝ}

def term (i : Fin n) : Mat (Fin n) := zed i * zed (next i) + ex i
def bracket (H A : Mat (Fin n)) := H*A - A*H
def nested (i : Fin n) : ℕ → Mat (Fin n)
  | 0 => zed i
  | r+1 => bracket (ringH n) (nested i r)

def Outside (b r : ℕ) (j : Fin n) := j.val+r < b ∨ b+r < j.val
def Supported (b r : ℕ) (A : Mat (Fin n)) :=
  ∀ j : Fin n, Outside b r j → Commute A (zed j) ∧ Commute A (ex j)

theorem start_support (h : b < n) : Supported b 0 (zed (↑b:Fin n)) := by
  intro j hj
  have he : j ≠ (↑b:Fin n) := by
    rw [ne_eq,Fin.natCast_eq_mk h,Fin.ext_iff];unfold Outside at hj;simp;omega
  exact ⟨zz_comm _ _,(zm_comm _ _ (show (↑b:Fin n) ∉ ({j} : Finset _) by simp [he.symm])).symm⟩

theorem term_clear (hi : j ≠ i) (hx : j ≠ next i) :
    Commute (term i) (zed j) ∧ Commute (term i) (ex j) := by
  have h₁ : Commute (zed i) (zed j) := zz_comm _ _
  have h₂ : Commute (zed (next i)) (zed j) := zz_comm _ _
  have h₃ : Commute (ex i) (zed j) := zm_comm _ _ (by simp [hi])
  have h₄ : Commute (zed i) (ex j) := (zm_comm _ {j} (by simp [hi.symm])).symm
  have h₅ : Commute (zed (next i)) (ex j) := (zm_comm _ {j} (by simp [hx.symm])).symm
  have h₆ : Commute (ex i) (ex j) := mm_comm _ _
  exact ⟨(h₁.mul_left h₂).add_left h₃,(h₄.mul_left h₅).add_left h₆⟩

def active (b r : ℕ) := Icc (b-(r+1)) (b+r)

theorem trim (ha : Supported b r A) (hl : r < b) (hr : b+r+1 < n) :
    bracket (ringH n) A = - ∑ j ∈ active b r, bracket (term (↑j:Fin n)) A := by
  have hh : bracket (ringH n) A = -∑ i, bracket (term i) A := by
    simp only [bracket,ringH,ising,term,neg_mul,mul_neg,sum_sub_distrib,Finset.sum_mul,
      Finset.mul_sum,neg_sub']
  rw [hh];congr 1
  rw [show (∑ i, bracket (term i) A) = ∑ j ∈ range n, bracket (term (↑j:Fin n)) A by
    rw [← Fin.sum_univ_eq_sum_range];simp]
  symm
  apply sum_subset
  · intro j hj
    rw [active,mem_Icc] at hj;rw [mem_range];omega
  intro j hj hx
  rw [mem_range] at hj
  rw [active,mem_Icc] at hx
  have he : (↑j:Fin n).val = j := by rw [Fin.natCast_eq_mk hj]
  have h₁ := ha (↑j:Fin n) (by unfold Outside;omega)
  have h₂ := ha (next (↑j:Fin n)) (by unfold Outside;rw [next_val];split <;> omega)
  exact sub_eq_zero.mpr (((h₁.1.mul_right h₂.1).add_right h₁.2).eq.symm)

end Cycles.Optic
