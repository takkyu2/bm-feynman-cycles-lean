module

public import Cycles.Dominates
public import Cycles.TraceGap
public import Cycles.SpinGap

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

def gap (L : ℕ) : ℝ := 1 / (10000000000 * volume L)

theorem gap_pos (L : ℕ) : 0 < gap L := by
  have := vol_pos L
  unfold gap;positivity

theorem gap_le (h : Fits w N) : gap L ≤ gamma L * N / 16 := by
  have hp : (0:ℝ) < volume L := Nat.cast_pos.mpr (vol_pos L)
  have hn : 2 * (volume L:ℝ) ≤ N := by exact_mod_cast h.bounds.1
  rw [gap,gamma]
  field_simp
  linarith only [hp,hn]

theorem spin_le (L : ℕ) : gap L ≤ (1/period L:ℝ) / 2 := by
  have hp : (0:ℝ) < period L := Nat.cast_pos.mpr (period_pos L)
  have hn : (1:ℝ) ≤ period L := by exact_mod_cast (period_pos L)
  rw [gap,volume,Nat.cast_pow]
  field_simp
  nlinarith

theorem q_bound (h : Fits w N) {t : ℝ} (ht : 0 ≤ t) :
    Swap.ratio N (t/2*gamma L) ≤ (N:ℝ)^2 * Real.exp (-t*gap L) := by
  rw [Swap.ratio]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (gap_le h) ht]

theorem q_small (h : Fits w N) :
    ∀ᶠ t : ℝ in atTop, Swap.ratio N (t/2*gamma L) ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop
    (2*(N:ℝ)^2 / gap L)] with t ht hn
  refine (q_bound h ht).trans ?_
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [(div_le_iff₀ (gap_pos L)).mp hn,Real.add_one_le_exp (t*gap L)]

theorem gap_result (h : Fits w N) : Gap (G w N) 0 (vac w N) (gap L) := by
  let D := (Fintype.card (Word L):ℝ)
  apply gap_by_trace (G_symm w N) (vac_unit h) (G_vac w N) (gap_pos L) (2*D+2*(N:ℝ)^2)
  filter_upwards [q_small h,eventually_ge_atTop (0:ℝ)] with t hq ht
  have hc : spinRatio L (t/2) - 1 ≤ D * Real.exp (-t*gap L) := by
    obtain ⟨u,_,hu⟩ := Spin.spin_gap L
    refine (sub_le_iff_le_add'.mpr (hu.trace_ub (show 0 ≤ t/2 by positivity))).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (spin_le L) ht]
  refine (return_bound h ht hq).trans ?_
  have hl := sub_nonneg.mpr (Spin.spin_lb L (t/2))
  linarith only [mul_le_mul_of_nonneg_right hq hl,hc,q_bound h ht]

end Cycles.Mark
