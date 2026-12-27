module

public import Cycles.Dirichlet
public import Cycles.Orbit

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

open Equiv (swap)

theorem graph_sq (f : Hall w N → ℝ) :
    2 * (density f ⬝ᵥ (rename w N).graph *ᵥ density f) =
    ∑ η, weight w N η * ∑ X, SpaceMix.all (portion f η) X := by
  rw [Swap.Action.form_sq]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm,Fintype.sum_sigma]
  simp only [Finset.mul_sum,SpaceMix.all]
  refine sum_congr rfl fun η _ => sum_congr rfl fun X _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let x : Hall w N := ⟨η,X⟩
  let y := (rename w N).act x (swap i j)
  have h : vac w N y = vac w N x := rfl
  change (density f x - density f y)^2 =
    weight w N x.1 * (f y - f x + ((0 : Fin N → ℝ) i - (0 : Fin N → ℝ) j))^2
  rw [density,density,h,← vac_sq]
  simp only [Pi.zero_apply];ring

theorem graph_bound (h : Fits w N) (v : Hall w N → ℝ) :
    v ⬝ᵥ (rename w N).graph *ᵥ v ≤
      622339200*(volume L:ℝ)^2 * (v ⬝ᵥ G w N *ᵥ v) := by
  let f := undress v
  have he : density f = v := restore _
  have hq := sum_le_sum (s := univ) fun η _ =>
    mul_le_mul_of_nonneg_left (all_part f η h false) (weight_nn w N η)
  rw [← graph_sq f] at hq
  simp_rw [mul_left_comm (weight w N _) (124467840*(volume L:ℝ)^2)] at hq
  rw [← Finset.mul_sum,he] at hq
  have ht := varied_lower false 0 f
  rw [form,he] at ht
  linarith only [hq,mul_le_mul_of_nonneg_left ht (sq_nonneg (volume L:ℝ))]

theorem G_nn (v : Hall w N → ℝ) : 0 ≤ v ⬝ᵥ G w N *ᵥ v := by
  have h := varied_nn false 0 (undress v)
  rw [form,restore] at h
  linarith

def gamma (L : ℕ) : ℝ := 1 / (1000000000 * (volume L:ℝ)^2)

theorem gamma_pos (L : ℕ) : 0 < gamma L := by
  have := vol_pos L
  unfold gamma;positivity

theorem dominates (h : Fits w N) (v : Hall w N → ℝ) :
    gamma L * (v ⬝ᵥ (rename w N).graph *ᵥ v) ≤ v ⬝ᵥ G w N *ᵥ v := by
  have := vol_pos L
  rw [gamma,one_div,inv_mul_le_iff₀ (by positivity)]
  exact (graph_bound h v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (G_nn _))

theorem return_bound (h : Fits w N) {t : ℝ} (ht : 0 ≤ t)
    (hs : Swap.ratio N (t/2*gamma L) ≤ 1/2) :
    (heat t (G w N)).trace ≤ (1+2*Swap.ratio N (t/2*gamma L)) * spinRatio L (t/2) := by
  simpa only [projected h] using (rename w N).compare h.two ht (G_symm w N)
    (heat_nn (by positivity)) (G_commutes w N) (dominates h) (gamma_pos _).le hs

theorem return_lower (h : Fits w N) (t : ℝ) : 1 ≤ (heat t (G w N)).trace := by
  have hv : G w N *ᵥ vac w N = (0:ℝ) • vac w N := by rw [G_vac,zero_smul]
  simpa [traceZ] using traceZ_lower (G_symm w N) (vac_unit h) hv t

end Cycles.Mark
