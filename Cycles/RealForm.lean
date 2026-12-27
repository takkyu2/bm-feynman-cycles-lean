module

public import Cycles.Kernel

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
variable {X : Type} [Fintype X] {A B : Matrix X X ℝ} {v w : X → ℝ}

theorem sq_nn (v : X → ℝ) : 0 ≤ v ⬝ᵥ v := sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem sq_pos (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  (sq_nn _).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

theorem move (A : Matrix X X ℝ) (v w : X → ℝ) :
    v ⬝ᵥ A *ᵥ w = (Aᵀ *ᵥ v) ⬝ᵥ w := by rw [dotProduct_mulVec,mulVec_transpose]

theorem twice (v w : X → ℝ) : 2 * |v ⬝ᵥ w| ≤ v ⬝ᵥ v + w ⬝ᵥ w := by
  have ha := sq_nn (v + w)
  have hb := sq_nn (v - w)
  simp only [add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,dotProduct_comm w v] at ha hb
  rcases le_total 0 (v ⬝ᵥ w) with h|h
  · rw [abs_of_nonneg h];linarith
  rw [abs_of_nonpos h];linarith

def Projector (P : Matrix X X ℝ) := Pᵀ = P ∧ P * P = P

theorem Projector.form (h : Projector A) (v : X → ℝ) :
    v ⬝ᵥ A *ᵥ v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  have he := move A v (A *ᵥ v)
  rw [h.1,mulVec_mulVec,h.2] at he
  exact he

theorem Projector.nonneg (h : Projector A) (v : X → ℝ) : 0 ≤ v ⬝ᵥ A *ᵥ v := by
  rw [h.form]; exact sq_nn _

theorem Projector.mul (h : Projector A) (k : Projector B) (hc : A * B = B * A) :
    Projector (A * B) := by
  constructor
  · rw [transpose_mul,k.1,h.1,hc]
  rw [mul_assoc,← mul_assoc B,hc.symm,← mul_assoc,← mul_assoc,h.2,mul_assoc,k.2]

variable [DecidableEq X]

theorem Projector.comp (h : Projector A) : Projector (1 - A) := by
  constructor
  · rw [transpose_sub,transpose_one,h.1]
  rw [mul_sub,mul_one,sub_mul,one_mul,h.2,sub_self,sub_zero]

theorem Projector.intersection (h : Projector A) (k : Projector B)
    (hc : A * B = B * A) (v : X → ℝ) :
    v ⬝ᵥ v - v ⬝ᵥ (A * B) *ᵥ v ≤ (v ⬝ᵥ v - v ⬝ᵥ A *ᵥ v) + (v ⬝ᵥ v - v ⬝ᵥ B *ᵥ v) := by
  have hn := (h.comp.mul k.comp (by simp only [mul_sub,sub_mul,mul_one,one_mul,hc];abel)).nonneg v
  rw [mul_sub,mul_one,sub_mul,one_mul,sub_mulVec,sub_mulVec,sub_mulVec,one_mulVec,
    dotProduct_sub,dotProduct_sub,dotProduct_sub] at hn
  linarith

theorem proj_half (h : Aᵀ = A) (hs : A * A = 1) :
    Projector ((1/2:ℝ) • (1 - A)) := by
  constructor
  · rw [transpose_smul,transpose_sub,h,transpose_one]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_sub,mul_one,sub_mul,one_mul,hs,
    show (1-A) - (A-1) = (2:ℝ) • (1-A) by rw [two_smul]; abel,smul_smul]
  norm_num

theorem proj_half_id (A : Matrix X X ℝ) (v : X → ℝ) :
    2*(v ⬝ᵥ v - v ⬝ᵥ ((1/2:ℝ) • (1-A)) *ᵥ v) = v ⬝ᵥ v + v ⬝ᵥ A *ᵥ v := by
  rw [smul_mulVec,sub_mulVec,one_mulVec,dotProduct_smul,dotProduct_sub,smul_eq_mul];ring

theorem trace_flip (hs : B * B = -1) (h : A * B = -(B * A)) : A.trace = 0 := by
  have he := Matrix.trace_mul_comm (A*B) B
  rw [mul_assoc,hs,mul_neg,mul_one,trace_neg,h,mul_neg,← mul_assoc,hs,neg_mul,one_mul,
    neg_neg] at he
  linarith

end Cycles.RForm
