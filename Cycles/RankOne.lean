module

public import Cycles.RealForm

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
variable {X : Type} [Fintype X] {P : Matrix X X ℝ} {v : X → ℝ}

theorem frob (A : Matrix X X ℝ) : (Aᵀ * A).trace = ∑ i, ∑ j, (A j i)^2 := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem frob_zero (A : Matrix X X ℝ) (h : (Aᵀ*A).trace ≤ 0) : A = 0 := by
  rw [frob] at h
  have he i (_ : i ∈ univ) : 0 ≤ ∑ j, (A j i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hz := (sum_eq_zero_iff_of_nonneg he).mp (le_antisymm h (sum_nonneg he))
  ext i j
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    (hz j (mem_univ _)) i (mem_univ _))

theorem rank_one (hp : Projector P) (ht : P.trace = 1) (hv : v ⬝ᵥ v = 1)
    (he : 1 ≤ v ⬝ᵥ P *ᵥ v) : P = vecMulVec v v := by
  apply sub_eq_zero.mp
  apply frob_zero
  rw [transpose_sub,transpose_vecMulVec,hp.1,mul_sub,sub_mul,sub_mul,hp.2,
    vecMulVec_mul_vecMulVec,hv,one_smul,trace_sub,trace_sub,trace_sub,ht,
    trace_mul_comm (vecMulVec v v) P, mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,hv,
    dotProduct_comm _ v]
  linarith

theorem outer (v x : X → ℝ) : vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
  funext i
  rw [vecMulVec_mulVec,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  exact mul_comm _ _

theorem outer_form (v x : X → ℝ) : x ⬝ᵥ (vecMulVec v v) *ᵥ x = (v ⬝ᵥ x)^2 := by
  rw [outer,dotProduct_smul,smul_eq_mul,dotProduct_comm x v,sq]

theorem outer_projector (hv : v ⬝ᵥ v = 1) : Projector (vecMulVec v v) :=
  ⟨transpose_vecMulVec _ _,by rw [vecMulVec_mul_vecMulVec,hv,one_smul]⟩

theorem residual (hv : v ⬝ᵥ v = 1) (x : X → ℝ) : 0 ≤ x ⬝ᵥ x - (v ⬝ᵥ x)^2 := by
  have h := (outer_projector hv).comp.nonneg x
  rwa [sub_mulVec,one_mulVec,dotProduct_sub,outer_form] at h

end Cycles.RForm
