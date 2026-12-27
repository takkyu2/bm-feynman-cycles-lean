module

public import Cycles.Reduced
public import Cycles.Absolute

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

theorem bare_blocks {L q : ℕ} (t r : ℝ) (I J : Fin q → Site L)
    (h : Path.count I ≠ Path.count J) : reduced t r I J = 0 := by
  exact Bare.other t r h

theorem bare_modes {L q : ℕ} {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (u : (Fin q → Site L) → ℂ)
    (hu : ∑ I, ‖u I‖^2 = 1) : ‖occupation t r u‖ ≤ (q.factorial:ℝ) * 21^q := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun I _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun J _ => Bare.mode_term ht r u I J)) ?_)
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  have hs : (∑ I, ∑ J, ‖u J‖^2 * Bare.weight J I) = ∑ I, ∑ J, ‖u I‖^2 * Bare.weight I J :=
    sum_comm
  rw [hs]
  linarith only [Bare.mode_row u hu]

theorem no_condensate (q : ℕ) (r : ℝ) (u : (L : ℕ) → (Fin q → Site L) → ℂ)
    (hu : ∀ L, ∑ I, ‖u L I‖^2 = 1) :
    Tendsto (fun L => ‖occupation (beta L) r (u L)‖ / volume L) atTop (𝓝 0) := by
  refine squeeze_zero (fun L => by positivity) (fun L =>
    div_le_div_of_nonneg_right (bare_modes (beta_pos L).le r (u L) (hu L))
      (Nat.cast_nonneg (volume L))) (vol_top.const_div_atTop _)

theorem compressibility {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r)) ∧
    HasDerivAt pInf (density r) r ∧
    Tendsto (fun z => 2*(pInf (r+z)-pInf r-density r*z)/z^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (2/(1-r)^3)) := by
  have h : r < 1 := by linarith
  refine ⟨absolute_pressure hr hr',differential h,(both_sides h).congr'
    (Eventually.of_forall fun z => ?_)⟩
  simp only [pInf];ring

end Cycles
