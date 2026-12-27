module

public import Cycles.Seats
public import Cycles.Sector

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Bare

open Matrix Cycles.Path
variable {L q : ℕ} {I J : Fin q → Site L} {x y z : State L}

theorem lower_rule (h : annihilate I y x ≠ 0) :
    y.label = x.label ∧ y.spin = x.spin ∧ ∀ z, (y.n z).val + count I z = (x.n z).val := by
  rw [annihilate,Matrix.of_apply] at h
  exact of_not_not fun hn => h (ite_eq_right hn)

theorem lower_unique (h : annihilate I y x ≠ 0) (h' : annihilate I z x ≠ 0) : y = z := by
  obtain ⟨hl,hs,hv⟩ := lower_rule h
  obtain ⟨hl',hs',hv'⟩ := lower_rule h'
  refine ext_state (hl.trans hl'.symm) ?_ (hs.trans hs'.symm)
  funext v
  have he := (hv v).trans (hv' v).symm
  rw [charge,charge,hs,hs',Nat.add_right_cancel he]

theorem lower_sq (I : Fin q → Site L) (y x : State L) : ‖annihilate I y x‖^2 ≤ (21:ℝ)^q := by
  have h : ∏ z, (x.n z).val.descFactorial (count I z) ≤ (21:ℕ)^q := by
    refine (prod_le_prod (g:=fun z => (21:ℕ)^count I z) (fun z _ =>
      (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))).trans_eq ?_
    rw [prod_pow_eq_pow_sum,count_total]
  rw [annihilate,Matrix.of_apply]
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
    exact_mod_cast h
  rw [norm_zero,sq,zero_mul];positivity

end Cycles.Bare
