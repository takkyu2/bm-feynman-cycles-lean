module

public import Cycles.Embed

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

open Spin Mark Optic
variable {w w' : Labels L} {u v : Word L → ℝ}

theorem lift_propagate (w : Labels L) (u v : Word L → ℝ) (r E : ℝ) (ht : 0 ≤ t) :
    insertSpin w u ⬝ᵥ propagate (K L r) (valAt w r + E) t *ᵥ insertSpin w v =
      u ⬝ᵥ propagate (spinK L) E t *ᵥ v := by
  rw [insert_dot]
  suffices he : ∀ x, (propagate (K L r) (valAt w r + E) t *ᵥ insertSpin w v) (liftSpin w x) =
      (propagate (spinK L) E t *ᵥ v) x by simp only [he]
  intro x
  rw [mulVec,dotProduct,insert_sum,mulVec,dotProduct]
  refine sum_congr rfl fun y _ => ?_
  rw [propagate,propagate,Matrix.smul_apply,Matrix.smul_apply,lifted_heat w x y r ht,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← Real.exp_add]
  ring_nf

def productGround (L : ℕ) : Word L → ℝ := tensor (rows L) (fun _ => vacuum L)
def lifted (w : Labels L) := insertSpin w (productGround L)
def resting (w : Labels L) (r : ℝ) := valAt w r + spinFloor L

theorem product_gap (L : ℕ) : Gap (spinK L) (spinFloor L) (productGround L) (1/period L) :=
  good_spin (ground L)

theorem lifted_dot (w z : Labels L) :
    lifted w ⬝ᵥ lifted z = if w=z then 1 else 0 := by
  rw [lifted,lifted,insert_orthogonal,(product_gap L).2.1]

theorem lifted_eigen (w : Labels L) (r : ℝ) :
    K L r *ᵥ lifted w = resting w r • lifted w := by
  rw [lifted,row_lift,(product_gap L).2.2.1,resting,add_comm (valAt w r),← add_smul]
  funext x
  rw [Pi.smul_apply,insertSpin,insertSpin]
  split
  · rfl
  rw [smul_zero]

end Cycles.Probe
