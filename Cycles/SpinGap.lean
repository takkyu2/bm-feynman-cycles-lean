module

public import Cycles.SpinLow
public import Cycles.Band

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix RForm
variable {L : ℕ}

theorem tensor_gap {U : Mat (Fin (L+5))} {d u : Vec (Fin (L+5))}
    (h : Ground (L+5) u) (hf : Frame (ringH _) U d) (y : Word L) :
    (tensor (rows L) (fun _ => u) ⬝ᵥ (tensors (rows L) U).col y)^2 = 1 ∨
      spinFloor L + 1/(period L:ℝ) ≤ multi (rows L) d y := by
  have hq := ground_gap h
  have hl (i : Line L) := hq.band hf (rows L y i)
  by_cases ha : ∀ i, d (rows L y i) = base (L+5)
  · left
    change (tensor (rows L) (fun _ => u) ⬝ᵥ tensor (rows L) (fun i => U.col (rows L y i)))^2 = _
    rw [tensor_dot,← prod_pow]
    apply prod_eq_one
    intro i _
    rcases hl i with hi|hi
    · exact hi.2
    linarith only [ha i,hi.1,hq.2.2.2.1]
  push Not at ha
  obtain ⟨j,hj⟩ := ha
  right
  have ht : 1/(period L:ℝ) ≤ d (rows L y j) - base (L+5) := by
    rcases hl j with h|h
    · exact (hj h.1).elim
    exact le_sub_iff_add_le'.mpr h.1
  have hv (i : Line L) (_ : i ∈ univ) : 0 ≤ d (rows L y i) - base (L+5) := by
    rcases hl i with h'|h'
    · rw [h'.1,sub_self]
    linarith only [h'.1,hq.2.2.2.1]
  have hs := ht.trans (single_le_sum hv (mem_univ _))
  rw [sum_sub_distrib,sum_const,card_univ,lines_card,nsmul_eq_mul,← floor_eq] at hs
  exact le_sub_iff_add_le'.mp hs

theorem good_spin {u : Vec (Fin (L+5))} (h : Ground (L+5) u) :
    Gap (spinK L) (spinFloor L) (tensor (rows L) (fun _ => u)) (1/period L) := by
  obtain ⟨U,d,hf⟩ := RForm.split (ising_sym (@next (L+5) _))
  have hs : (spinK L)ᵀ = spinK L := by rw [spin_eq,ising_sym]
  refine frame_gap (spin_frame hf) hs ?_ ?_ (one_div_pos.mpr (Nat.cast_pos.mpr (period_pos _)))
    (tensor_gap h hf)
  · simp only [tensor_dot,h.2.1,prod_const_one]
  have he := row_eigen (L:=L) (v:=fun _ => u) (d:=fun _ => base (L+5))
    (fun _ => h.2.2.2.1)
  rwa [floor_eq,← lines_card,← card_univ,← nsmul_eq_mul,← sum_const]

theorem spin_gap (L : ℕ) : ∃ u, (∀ x, 0 < u x) ∧ Gap (spinK L) (spinFloor L) u (1/period L) := by
  obtain ⟨u,hu⟩ := physical_ground (L+5)
  exact ⟨_,fun _ => prod_pos fun _ _ => hu.1 _,good_spin hu⟩

end Cycles.Spin
