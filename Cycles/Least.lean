module

public import Cycles.RealForm

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Least

open RForm
variable {X Y Z : Type} [Fintype Y]

theorem residual (A : (Z → ℝ) →ₗ[ℝ] (Y → ℝ)) (D : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) :
    ∃ P : (Z → ℝ) →ₗ[ℝ] (Y → ℝ), ∀ d,
    (∃ f, A d + D f = P d) ∧ ∀ f, P d ⬝ᵥ P d ≤ (A d + D f) ⬝ᵥ (A d + D f) := by
  let U : (Y → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ Y :=
    { toFun := WithLp.toLp 2, invFun := WithLp.ofLp, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let R := LinearMap.range (U.toLinearMap.comp D)
  let T := R.starProjection.toLinearMap.comp (U.toLinearMap.comp A)
  let P := A - U.symm.toLinearMap.comp T
  have hp (d) : U (P d) = U (A d) - R.starProjection (U (A d)) := by
    rw [show P d = A d - U.symm (T d) from rfl,map_sub,U.apply_symm_apply];rfl
  refine ⟨P,fun d => ⟨?_,fun f => ?_⟩⟩
  · have hr : R.starProjection (U (A d)) ∈ R := (R.orthogonalProjectionOnto _).property
    obtain ⟨f,hf⟩ : ∃ f, U (D f) = R.starProjection (U (A d)) := hr
    refine ⟨-f,U.injective ?_⟩
    rw [map_add,map_neg,map_neg,hf,hp,sub_eq_add_neg]
  let y := U (P d)
  let z := U (A d + D f) - y
  have hz : z ∈ R := by
    have he : z = R.starProjection (U (A d)) + U (D f) := by
      dsimp only [z,y];rw [hp,map_add];abel
    rw [he];exact R.add_mem (R.orthogonalProjectionOnto _).property ⟨f,rfl⟩
  have hy : y ∈ Rᗮ := by
    dsimp only [y]
    rw [hp]; exact Submodule.sub_starProjection_mem_orthogonal _
  have hi := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z
    ((Submodule.mem_orthogonal' R y).mp hy z hz)
  have hn : y + z = U (A d + D f) := by dsimp only [z];abel
  have he (v : Y → ℝ) : ‖U v‖^2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq];simp only [sq];rfl
  rw [hn,← sq,← sq,← sq,he,show y = U (P d) from rfl,he] at hi
  rw [hi];exact le_add_of_nonneg_right (sq_nonneg _)

end Cycles.Least
