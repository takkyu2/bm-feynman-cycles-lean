module

public import Cycles.Gap

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
variable {X : Type} [Fintype X] {H U : Matrix X X ℝ} {d v u : X → ℝ} {e g : ℝ}

theorem overlap_one (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (h : (u ⬝ᵥ v)^2 = 1) :
    v = (u ⬝ᵥ v) • u := by
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,dotProduct_comm v u,hv,hu]
  simp only [smul_eq_mul]
  linarith

theorem extend_gap (hs : Hᵀ = H) (hn : u ⬝ᵥ u = 1) (he : H *ᵥ u = e • u)
    (h : ∀ v : X → ℝ, u ⬝ᵥ v = 0 → (e+g) * (v ⬝ᵥ v) ≤ v ⬝ᵥ H *ᵥ v)
    (v : X → ℝ) :
    g * (v ⬝ᵥ v - (u ⬝ᵥ v)^2) ≤ v ⬝ᵥ H *ᵥ v - e * (v ⬝ᵥ v) := by
  have hz := h (v - (u ⬝ᵥ v) • u)
    (by rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,hn,mul_one,sub_self])
  have ht : u ⬝ᵥ H *ᵥ v = e * (u ⬝ᵥ v) := by rw [move,hs,he,smul_dotProduct,smul_eq_mul]
  simp only [mulVec_sub,mulVec_smul,he,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm v u,ht,hn] at hz
  linarith only [hz]

variable [DecidableEq X]

theorem frame_gap (h : Frame H U d) (hs : Hᵀ = H) (hn : u ⬝ᵥ u = 1)
    (he : H *ᵥ u = e • u) (hg : 0 < g)
    (hb : ∀ i, (u ⬝ᵥ U.col i)^2 = 1 ∨ e+g ≤ d i) : Gap H e u g := by
  refine ⟨hs,hn,he,hg,extend_gap hs hn he ?_⟩
  intro v hv
  rw [h.2,form_diag,← h.parseval,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases hb i with hi|hi
  · have hz : (Uᵀ *ᵥ v) i = 0 := by
      change U.col i ⬝ᵥ v = 0
      rw [overlap_one hn (h.unit i) hi,smul_dotProduct,hv,smul_zero]
    simp [hz]
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

end Cycles.RForm
