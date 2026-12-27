module

public import Cycles.AnyBasis

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

open Real
variable {Y : Type} [DecidableEq Y] {V : Y → X → ℝ} {a : Y → ℝ}

omit [DecidableEq X] in
theorem bessel (s : Finset Y) (h : ∀ i j, V i ⬝ᵥ V j = if i=j then 1 else 0) (x : X → ℝ) :
    ∑ i ∈ s, (x ⬝ᵥ V i)^2 ≤ x ⬝ᵥ x := by
  let y := ∑ i ∈ s, (x ⬝ᵥ V i) • V i
  have hy (j : Y) (hj : j ∈ s) : y ⬝ᵥ V j = x ⬝ᵥ V j := by
    simp only [y,sum_dotProduct,smul_dotProduct,h,smul_eq_mul,mul_ite,mul_one,mul_zero,
      sum_ite_eq',hj,ite_true]
  have h₁ : x ⬝ᵥ y = ∑ i ∈ s, (x ⬝ᵥ V i)^2 := by
    simp only [y,dotProduct_sum,dotProduct_smul,smul_eq_mul,sq]
  have h₂ : y ⬝ᵥ y = ∑ i ∈ s, (x ⬝ᵥ V i)^2 := by
    conv_lhs => arg 2;unfold y
    rw [dotProduct_sum];exact sum_congr rfl fun i hi => by rw [dotProduct_smul,hy i hi,
      smul_eq_mul,sq]
  have hh := sq_nn (x-y)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x,h₁,h₂] at hh
  linarith only [hh]

theorem Frame.weighted_bessel (hf : Frame H U d) (hs : Hᵀ = H) (s : Finset Y)
    (h : ∀ i j, V i ⬝ᵥ V j = if i=j then 1 else 0) (he : ∀ i, H *ᵥ V i = a i • V i)
    (x : X → ℝ) (f : ℝ → ℝ) (hp : ∀ t, 0 ≤ f t) :
    (∑ i ∈ s, (x ⬝ᵥ V i)^2 * f (a i)) ≤ ∑ j, (x ⬝ᵥ U.col j)^2 * f (d j) := by
  let z := ∑ j, (sqrt (f (d j)) * (Uᵀ *ᵥ x) j) • U.col j
  have h₁ (w : X → ℝ) (E : ℝ) (hw : H *ᵥ w = E • w) :
      (z ⬝ᵥ w)^2 = (x ⬝ᵥ w)^2 * f E := by
    have hz : z ⬝ᵥ w = sqrt (f E) * (x ⬝ᵥ w) := by
      conv_rhs => arg 2;arg 1;rw [← hf.expand x]
      simp only [z,sum_dotProduct,smul_dotProduct,smul_eq_mul,Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hd : d j = E
      · rw [hd,mul_assoc]
      rw [dotProduct_comm (U.col j),hf.ortho hs hw hd,mul_zero,mul_zero,mul_zero]
    rw [hz,mul_pow,Real.sq_sqrt (hp _),mul_comm]
  have hh := bessel s h z
  rw [← hf.norm_sum z] at hh
  simpa only [h₁ _ _ (he _),h₁ _ _ (hf.eigen _)] using hh

end Cycles.RForm
