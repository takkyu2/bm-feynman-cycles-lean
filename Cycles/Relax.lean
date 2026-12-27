module

public import Cycles.Dispersion

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

theorem Gap.lower (hg : Gap H e u g) (hf : Frame H U d) (i : X) : e ≤ d i := by
  rcases hg.band hf i with ⟨h,_⟩|⟨h,_⟩
  · exact h.ge
  linarith only [hg.2.2.2.1,h]

theorem prop_product (hs : Hᵀ = H) (e t s : ℝ) (u v : X → ℝ) :
    (propagate H e t *ᵥ u) ⬝ᵥ (propagate H e s *ᵥ v) =
      u ⬝ᵥ (propagate H e (t+s) *ᵥ v) := by
  have ha : propagate H e (t+s) = propagate H e t * propagate H e s := by
    simp only [propagate,heat,add_mul,Real.exp_add,mul_smul,neg_add,add_smul,
      Matrix.smul_mul,Matrix.mul_smul]
    rw [Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _),smul_comm]
  rw [ha,← mulVec_mulVec,move (propagate H e t) u,prop_symm hs]

theorem prop_square (hs : Hᵀ = H) (e t : ℝ) (u v : X → ℝ) :
    (propagate H e (t/2) *ᵥ u) ⬝ᵥ (propagate H e (t/2) *ᵥ v) =
      u ⬝ᵥ (propagate H e t *ᵥ v) := by rw [prop_product hs,add_halves]

theorem prop_nonneg (hs : Hᵀ = H) (e t : ℝ) (u : X → ℝ) :
    0 ≤ u ⬝ᵥ propagate H e t *ᵥ u := by rw [← prop_square hs];exact sq_nn _

theorem Gap.contract (hg : Gap H e u g) (v : X → ℝ) (ht : 0 ≤ t) :
    v ⬝ᵥ propagate H e t *ᵥ v ≤ v ⬝ᵥ v := by
  obtain ⟨U,d,hf⟩ := RForm.split hg.1
  rw [hf.corr,← hf.norm_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_of_le_one_left (mul_self_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sub_nonneg.mpr (hg.lower hf i))))

theorem soft_exp {x : ℝ} (h : 0 ≤ x) :
    x^2 * Real.exp (-x) ≤ 16 * Real.exp (-(x/2)) := by
  have ha : x ≤ 4 * Real.exp (x/4) := by linarith only [Real.add_one_le_exp (x/4)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h ha 2) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),mul_assoc,← Real.exp_add,← Real.exp_add]
  ring_nf

theorem Gap.relax (hg : Gap H e u g) (v : X → ℝ) (ht : 0 ≤ t) :
    t^2 * (shifted H e (propagate H e (t/2) *ᵥ v) ⬝ᵥ shifted H e (propagate H e (t/2) *ᵥ v)) ≤
      16 * (v ⬝ᵥ propagate H e (t/2) *ᵥ v) := by
  have hh : shifted H e (propagate H e (t/2) *ᵥ v) = propagate H e (t/2) *ᵥ shifted H e v := by
    rw [shifted,shifted,mulVec_sub,mulVec_smul,mulVec_mulVec,
      ← prop_commute _ _ _ (rfl : H * H = H * H),← mulVec_mulVec]
  obtain ⟨U,d,hf⟩ := RForm.split hg.1
  rw [hh,prop_square hg.1,hf.corr,hf.corr,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : shifted H e v ⬝ᵥ U.col i = (d i-e)*(v ⬝ᵥ U.col i) := by
    have ha := move H v (U.col i)
    rw [hg.1,hf.eigen,dotProduct_smul,smul_eq_mul] at ha
    rw [shifted,sub_dotProduct,smul_dotProduct,smul_eq_mul,← ha,sub_mul]
  rw [he,neg_mul,neg_mul,div_mul_eq_mul_div]
  have h := soft_exp (mul_nonneg ht (sub_nonneg.mpr (hg.lower hf i)))
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (v ⬝ᵥ U.col i))]

end Cycles.RForm
