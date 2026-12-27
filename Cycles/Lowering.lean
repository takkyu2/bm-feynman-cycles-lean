module

public import Cycles.Fock
public import Cycles.Selection

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Bare

open Matrix Cycles.Path
variable {L q : ℕ} {I J : Fin q → Site L} {x y z : State L} {t r : ℝ}

theorem aligned (hh : heat t (K L r) x y ≠ 0)
    (hi : annihilate I z y ≠ 0) (hj : annihilate J z x ≠ 0) :
    y = x ∧ count I = count J := by
  obtain ⟨hl,hs,hv⟩ := lower_rule hi
  obtain ⟨hl',hs',hv'⟩ := lower_rule hj
  have he := ext_state (heat_support hh).1 (heat_support hh).2 (hs.symm.trans hs')
  subst y
  exact ⟨rfl,funext fun v => Nat.add_left_cancel ((hv v).trans (hv' v).symm)⟩

theorem matrix_support (hh : heat t (K L r) x y ≠ 0)
    (hg : ((annihilate I)ᴴ * annihilate J) y x ≠ 0) :
    y = x ∧ count I = count J := by
  rw [Matrix.mul_apply] at hg
  obtain ⟨z,_,h⟩ := exists_ne_zero_of_sum_ne_zero hg
  rw [Matrix.conjTranspose_apply] at h
  exact aligned hh (by intro hz;rw [hz,star_zero,zero_mul] at h;contradiction)
    (right_ne_zero_of_mul h)

theorem matrix_bd (I J : Fin q → Site L) (x : State L) :
    ‖((annihilate I)ᴴ * annihilate J) x x‖ ≤ (21:ℝ)^q := by
  rw [Matrix.mul_apply]
  by_cases h : ∃ z, annihilate J z x ≠ 0
  · obtain ⟨z,hz⟩ := h
    rw [sum_eq_single z]
    · rw [Matrix.conjTranspose_apply,norm_mul,norm_star]
      nlinarith only [lower_sq I z x,lower_sq J z x,sq_nonneg
        (‖annihilate I z x‖-‖annihilate J z x‖)]
    · intro y _ hn
      rw [show annihilate J y x = 0 by by_contra hy;exact hn (lower_unique hy hz),mul_zero]
    simp
  push Not at h
  simp only [h,mul_zero,sum_const_zero,norm_zero]
  positivity

end Cycles.Bare
