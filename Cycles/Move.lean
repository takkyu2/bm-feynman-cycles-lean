module

public import Cycles.Statement

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

variable {L : ℕ}

theorem diff_flip (η : Word L) (u : Bit L) :
    g (flip η u) u.1 = 1 - g η u.1 := by
  rcases u with ⟨e,i⟩
  have hz (b : Bool) : zsign b = 1 ∨ zsign b = -1 := by cases b <;> simp [zsign]
  let q := fun i : Fin 4 => zsign (η (e,i))
  have hp (s : Finset (Fin 4)) : ∏ j ∈ s, q j = 1 ∨ ∏ j ∈ s, q j = -1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha]
      rcases ih with ih|ih <;> rcases (show q a = 1 ∨ q a = -1 from hz _) with h|h <;>
        simp [ih,h]
  have he : (∏ j : Fin 4, zsign (flip η (e,i) (e,j))) = -(∏ j, q j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ q (mem_univ i)]
    have hs : zsign (flip η (e,i) (e,i)) = -q i := by
      simp only [q,flip,Function.update_self]
      cases η (e,i) <;> simp [zsign]
    rw [hs,neg_mul]
    congr 2
    apply prod_congr rfl
    intro j hj
    simp [q,flip,(mem_erase.mp hj).1]
  simp only [g,he]
  change (if -(∏ j, q j) = 1 then (1:ℤ) else 0) = 1 - (if ∏ j, q j = 1 then 1 else 0)
  rcases hp univ with h|h <;> norm_num [h]

theorem div_flip (η : Word L) (u : Bit L) (x : Site L) :
    divG (flip η u) x - divG η x = inc x u.1 * (1 - 2 * g η u.1) := by
  unfold divG
  rw [← sum_sub_distrib,sum_eq_single u.1]
  · rw [diff_flip]; ring
  · intro e _ he
    have h : g (flip η u) e = g η e := by
      have hh (j : Fin 4) : (e,j) ≠ u := fun h => he (congrArg Prod.fst h)
      simp [g,flip,hh]
    rw [h,sub_self]
  · simp

theorem number_charge (s : State L) :
    (number s : ℤ) = ∑ x, (charge s x + 4) := by
  simp only [charge,sub_add_cancel,sum_add_distrib,number,Nat.cast_sum,divG]
  rw [sum_comm (s := (univ : Finset (Site L))) (t := (univ : Finset (Edge L)))]
  simp [← sum_mul,inc,sum_sub_distrib]

theorem one_move {L : ℕ} {s t : State L} {u : Bit L} (h : Hop s t u) :
    charge t = charge s ∧ number t = number s ∧
      g t.spin u.1 - g s.spin u.1 = 1 - 2 * g s.spin u.1 := by
  obtain ⟨_,ht,hn⟩ := h
  have hc : charge t = charge s := by
    funext x
    simp only [charge,hn,ht]
    linarith [div_flip s.spin u x]
  refine ⟨hc,?_,?_⟩
  · have he : (number t : ℤ) = number s := by rw [number_charge,number_charge,hc]
    exact_mod_cast he
  · rw [ht,diff_flip]; ring

end Cycles
