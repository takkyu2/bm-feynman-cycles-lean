module

public import Cycles.Band

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

def propagate (H : Matrix X X ℝ) (e t : ℝ) := Real.exp (t*e) • heat t H

theorem prop_zero (H : Matrix X X ℝ) (e : ℝ) : propagate H e 0 = 1 := by
  simp [propagate,heat]

theorem prop_commute (H : Matrix X X ℝ) (e t : ℝ) (hc : H*A = A*H) :
    propagate H e t * A = A * propagate H e t := by
  have h : (-t) • H * A = A * ((-t) • H) := by rw [Matrix.smul_mul,Matrix.mul_smul,hc]
  rw [propagate,Matrix.smul_mul,Matrix.mul_smul,heat,Kernel.exp_intertwine h]

theorem Frame.prop (h : Frame H U d) (e t : ℝ) :
    propagate H e t =
      ∑ i, Real.exp (-t*(d i-e)) • vecMulVec (U.col i) (U.col i) := by
  rw [propagate,h.heat]
  ext x y
  rw [Matrix.smul_apply,Matrix.mul_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
    transpose_apply,Matrix.sum_apply,vecMulVec_apply,col_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show -t*(d i-e) = t*e+ -t*d i by ring,Real.exp_add];ring

theorem prop_symm (hs : Hᵀ = H) (e t : ℝ) : (propagate H e t)ᵀ = propagate H e t := by
  obtain ⟨U,d,h⟩ := RForm.split hs
  simp only [h.prop,transpose_sum,transpose_smul,transpose_vecMulVec]

theorem Frame.corr (h : Frame H U d) (u v : X → ℝ) (e t : ℝ) :
    u ⬝ᵥ propagate H e t *ᵥ v =
      ∑ i, Real.exp (-t*(d i-e)) * ((u ⬝ᵥ U.col i)*(v ⬝ᵥ U.col i)) := by
  simp only [h.prop,sum_mulVec,smul_mulVec,outer,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => by rw [dotProduct_comm v,mul_comm (u ⬝ᵥ U.col i)]

theorem Frame.prop_on (h : Frame H U d) (hs : Hᵀ = H) (he : H *ᵥ u = e • u)
    (a t : ℝ) : propagate H a t *ᵥ u = Real.exp (-t*(e-a)) • u := by
  conv_rhs => arg 2;rw [← one_mulVec (v := u),← prop_zero H a]
  simp only [h.prop,sum_mulVec,smul_mulVec,outer,Finset.smul_sum,neg_zero,zero_mul,
    Real.exp_zero,one_smul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : d i = e
  · rw [hi]
  rw [dotProduct_comm,h.ortho hs he hi,zero_smul,smul_zero,smul_zero]

theorem prop_fixed (hs : Hᵀ = H) (he : H *ᵥ u = e • u) (t : ℝ) :
    propagate H e t *ᵥ u = u := by
  obtain ⟨U,d,h⟩ := RForm.split hs
  rw [h.prop_on hs he,sub_self,mul_zero,Real.exp_zero,one_smul]

theorem Gap.vacuum_limit (hg : Gap H e u g) :
    Tendsto (propagate H e) atTop (𝓝 (vecMulVec u u)) := by
  obtain ⟨U,d,h⟩ := RForm.split hg.1
  have ht (i : X) (_ : i ∈ univ) : Tendsto (fun t =>
      Real.exp (-t*(d i-e)) • vecMulVec (U.col i) (U.col i)) atTop
      (𝓝 ((u ⬝ᵥ U.col i)^2 • vecMulVec u u)) := by
    rcases hg.band h i with ⟨he,hi⟩ | ⟨he,hi⟩
    · have hp : vecMulVec (U.col i) (U.col i) = vecMulVec u u := by
        conv_lhs => rw [overlap_one hg.2.1 (h.unit i) hi]
        ext x y; simp only [vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
        linear_combination u x * u y * hi
      simp only [he,sub_self,mul_zero,Real.exp_zero,one_smul,hp,hi]
      exact tendsto_const_nhds
    have hd : 0 < d i - e := by linarith only [he,hg.2.2.2.1]
    have ha := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hd)
    simpa only [Function.comp_apply,id,neg_mul,hi,zero_pow (by decide : 2 ≠ 0),zero_smul] using
      ha.smul_const (vecMulVec (U.col i) (U.col i))
  have ha := tendsto_finsetSum univ ht
  simp only [← h.prop,← Finset.sum_smul,h.norm_sum,hg.2.1,one_smul] at ha
  exact ha

end Cycles.RForm
