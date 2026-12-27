module

public import Cycles.Band
public import Cycles.Order

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
variable {X : Type} [Fintype X] [DecidableEq X] {H U : Matrix X X ℝ} {d u : X → ℝ}
  {g t : ℝ}

theorem Frame.sub_ground (h : Frame H U d) (hs : Hᵀ = H) (hu : u ⬝ᵥ u = 1)
    (he : H *ᵥ u = 0) (t : ℝ) :
    (Cycles.heat t H).trace - 1 =
      ∑ i, (1 - (u ⬝ᵥ U.col i)^2) * Real.exp (-t*d i) := by
  have he' : H *ᵥ u = (0:ℝ) • u := by rw [he,zero_smul]
  conv_lhs => rw [h.trace,← hu,← h.norm_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hz : d i = 0
  · simp [hz]
  rw [h.ortho hs he' hz];ring

theorem gap_by_trace (hs : Hᵀ = H) (hu : u ⬝ᵥ u = 1) (he : H *ᵥ u = 0)
    (hg : 0 < g) (C : ℝ) (ht : ∀ᶠ t : ℝ in atTop, (Cycles.heat t H).trace ≤ 1+C*Real.exp (-t*g)) :
    Gap H 0 u g := by
  obtain ⟨U,d,h⟩ := RForm.split hs
  refine frame_gap h hs hu (by rw [he,zero_smul]) hg fun i => ?_
  by_cases hi : (u ⬝ᵥ U.col i)^2 = 1
  · exact Or.inl hi
  have hw (i : X) : 0 ≤ 1 - (u ⬝ᵥ U.col i)^2 := by
    simpa only [h.unit] using residual hu (U.col i)
  have hp := lt_of_le_of_ne (hw i) (Ne.symm (sub_ne_zero.mpr (Ne.symm hi)))
  right
  rw [zero_add]
  by_contra! hl
  obtain ⟨t,ht',ht''⟩ := (ht.and
    (eventually_gt_atTop (C / ((1 - (u ⬝ᵥ U.col i)^2) * (g-d i))))).exists
  have hn := sub_pos.mpr hl
  have he' := (div_lt_iff₀ (mul_pos hp hn)).mp ht''
  have hh := sub_le_iff_le_add'.mpr ht'
  rw [h.sub_ground hs hu he] at hh
  have hle := (single_le_sum (f := fun j =>
    (1 - (u ⬝ᵥ U.col j)^2)*Real.exp (-t*d j))
    (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le) (mem_univ i)).trans hh
  have hq := mul_le_mul_of_nonneg_right hle (Real.exp_pos (t*g)).le
  rw [mul_assoc,mul_assoc C,← Real.exp_add,← Real.exp_add,neg_mul t g,
    neg_add_cancel,Real.exp_zero,mul_one] at hq
  have hv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t*d i+t*g)) hp.le
  linarith only [hv,hp,he',hq]

theorem gap_term (h : Gap H 0 u g) (t : ℝ) (ht : 0 ≤ t) :
    (Cycles.heat t H).trace - 1 ≤ Real.exp (-(t/2)*g) * (Cycles.heat (t/2) H).trace := by
  obtain ⟨U,d,hu⟩ := RForm.split h.1
  have he : H *ᵥ u = 0 := by rw [h.2.2.1,zero_smul]
  rw [hu.sub_ground h.1 h.2.1 he,hu.trace,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases h.band hu i with ⟨_,hi⟩|⟨hi,hz⟩
  · rw [hi,sub_self,zero_mul];positivity
  rw [hz,zero_pow (by norm_num : 2 ≠ 0),sub_zero,one_mul,← Real.exp_add,Real.exp_le_exp]
  nlinarith

end Cycles.RForm
