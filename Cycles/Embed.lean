module

public import Cycles.Velocity
public import Cycles.SpinGap
public import Cycles.Totals

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

open Spin Mark Optic
variable {w w' : Labels L} {u v : Word L → ℝ}

def insertSpin (w : Labels L) (u : Word L → ℝ) (s : State L) :=
  if s = liftSpin w s.spin then u s.spin else 0

theorem insert_at (w : Labels L) (u : Word L → ℝ) (x : Word L) :
    insertSpin w u (liftSpin w x) = u x := ite_eq_left rfl

theorem insert_sum (w : Labels L) (u : Word L → ℝ) (f : State L → ℝ) :
    ∑ s, f s * insertSpin w u s = ∑ x, f (liftSpin w x) * u x := by
  symm
  apply Fintype.sum_of_injective (liftSpin w) (lift_inj w)
  · intro s hs
    have hh : s ≠ liftSpin w s.spin := fun h => hs ⟨s.spin,h.symm⟩
    rw [insertSpin,ite_eq_right hh,mul_zero]
  intro x;rw [insert_at]

theorem insert_dot (w : Labels L) (u : Word L → ℝ) (f : State L → ℝ) :
    insertSpin w u ⬝ᵥ f = u ⬝ᵥ fun x => f (liftSpin w x) := by
  rw [dotProduct_comm,dotProduct_comm u]
  exact insert_sum w u f

theorem insert_orthogonal (w w' : Labels L) (u v : Word L → ℝ) :
    insertSpin w u ⬝ᵥ insertSpin w' v = if w=w' then u ⬝ᵥ v else 0 := by
  rw [insert_dot]
  split
  · rename_i h;subst w'
    simp only [insert_at]
  rename_i h
  have hh (x : Word L) : insertSpin w' v (liftSpin w x) = 0 := by
    rw [insertSpin,ite_eq_right (fun he => h (congrArg State.label he))]
  simp only [hh];exact dotProduct_zero _

theorem row_lift (w : Labels L) (r : ℝ) (u : Word L → ℝ) :
    K L r *ᵥ insertSpin w u = insertSpin w (spinK L *ᵥ u + valAt w r • u) := by
  funext s
  rw [mulVec,dotProduct,insert_sum]
  by_cases hs : s = liftSpin w s.spin
  · let z := s.spin
    have he : s = liftSpin w z := hs
    rw [he,insert_at]
    have hk (x : Word L) : K L r (liftSpin w z) (liftSpin w x) =
        (spinK L + valAt w r • (1:Matrix (Word L) (Word L) ℝ)) z x := by
      have hx : liftSpin w x ∈ sector (liftSpin w z) :=
        ⟨rfl,(lift_charge _ _).trans (lift_charge _ _).symm⟩
      have hh := Cycles.entry (self_sector _) hx r (-1)
      simpa only [neg_neg,one_smul,one_mul,bare_lift] using! hh
    simp only [hk]
    change ((_ + _) *ᵥ u) z = _
    rw [add_mulVec,smul_mulVec,one_mulVec]
  rw [insertSpin,ite_eq_right hs]
  refine sum_eq_zero fun x _ => ?_
  have hx : liftSpin w x ∉ sector s := by
    intro h
    apply hs
    exact ext_state h.1.symm (h.2.symm.trans ((lift_charge _ _).trans
      (lift_charge _ _).symm)) rfl
  rw [matrix_block (self_sector _) hx,zero_mul]

end Cycles.Probe
