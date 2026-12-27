module

public import Cycles.Generator

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Reflect

open Matrix RForm
open scoped Matrix.Norms.Operator

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {e : X ≃ (Y × Y)} {M N : Matrix X X ℝ} {t : ℝ}

def test (e : X ≃ Y × Y) (A : Matrix Y Y ℝ) (s : ℝ) (M N : Matrix X X ℝ) :=
  (M * duo e A A * N).trace + (M * N * duo e A A).trace -
  s * (M * duo e A 1 * N * duo e 1 A).trace

theorem test_lower (hm : Cone e M) (hn : Cone e N) (A : Matrix Y Y ℝ)
    {s : ℝ} (hs : s = 2 ∨ s = -2) : 0 ≤ test e A s M N := by
  refine hm.apply (f := fun P => test e A s P N) ?_ ?_ fun P => ?_
  · intro B C;simp only [test,add_mul,trace_add,mul_add];ring
  · intro c B;simp only [test,Matrix.smul_mul,trace_smul,smul_eq_mul];ring
  refine hn.apply (f := fun Q => test e A s (duo e P P) Q) ?_ ?_ fun Q => ?_
  · intro B C;simp only [test,mul_add,add_mul,trace_add];ring
  · intro c B;simp only [test,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul];ring
  simp only [test,duo_mul,mul_one,duo_trace]
  rcases hs with rfl | rfl
  · linarith only [sq_nonneg ((P*A*Q).trace - (P*Q*A).trace)]
  linarith only [sq_nonneg ((P*A*Q).trace + (P*Q*A).trace)]

omit [Fintype Y] [DecidableEq Y] in
theorem outer_trace (u : X → ℝ) (M : Matrix X X ℝ) :
    (vecMulVec u u * M).trace = u ⬝ᵥ M *ᵥ u := by
  rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem reflect (u : X → ℝ) (hu : Cone e (vecMulVec u u)) (hn : Cone e N)
    (hs : Nᵀ = N) (hg : N *ᵥ u = u) (A : Matrix Y Y ℝ) :
    |u ⬝ᵥ (duo e A 1) *ᵥ N *ᵥ (duo e 1 A) *ᵥ u| ≤ u ⬝ᵥ (duo e A A) *ᵥ u := by
  have hh (s : ℝ) (ht : s = 2 ∨ s = -2) := test_lower hu hn A ht
  simp only [test,mul_assoc,outer_trace,← mulVec_mulVec,hg] at hh
  have he := move N u (duo e A A *ᵥ u)
  rw [hs,hg] at he
  rw [abs_le]
  constructor <;> linarith only [hh 2 (Or.inl rfl),hh (-2) (Or.inr rfl),he]

theorem sandwich (u : X → ℝ) (hu : Cone e (vecMulVec u u)) (hn : Cone e N)
    (hs : Nᵀ = N) (hg : N *ᵥ u = u) (A : Matrix Y Y ℝ) (ha : Aᵀ = A ∨ Aᵀ = -A) :
    |(duo e A 1 *ᵥ u) ⬝ᵥ N *ᵥ (duo e 1 A *ᵥ u)| ≤
      |(duo e A 1 *ᵥ u) ⬝ᵥ (duo e 1 A *ᵥ u)| := by
  have hh := reflect u hu hn hs hg A
  have he : duo e A A = duo e A 1 * duo e 1 A := by rw [duo_mul,mul_one,one_mul]
  rw [he,← mulVec_mulVec] at hh
  have ht := move (duo e A 1) u (N *ᵥ duo e 1 A *ᵥ u)
  have ht' := move (duo e A 1) u (duo e 1 A *ᵥ u)
  rw [ht,ht',duo_t,transpose_one] at hh
  have hg' := hh.trans (le_abs_self _)
  rcases ha with ha|ha
  · rwa [ha] at hg'
  have hneg : duo e (-A) 1 = -duo e A 1 := by ext;simp [duo]
  rwa [ha,hneg,neg_mulVec,neg_dotProduct,abs_neg,neg_dotProduct,abs_neg] at hg'

end Cycles.Reflect
