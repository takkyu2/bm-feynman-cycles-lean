module

public import Cycles.Cross

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

open scoped ComplexConjugate
open CForm (n2 unit)
variable {t s z : ℝ} {p : Perm N}

variable {C D : Finset (Fin N)} {r x y : ℝ} {m : ℕ}

def shape (x y : ℝ) := (max 0 (1-x-y))^2/2

theorem cross_limit (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun L => J L (beta L) r a x y / beta L - -mobility L r a * shape x y)
      atTop (𝓝 0) := by
  let f (L) := regular L (beta L) r a (cross L x y) / beta L
  have he : Tendsto (fun L => J L (beta L) r a x y / beta L - f L) atTop (𝓝 0) := by
    have hb : Rapid (fun L => average L (beta L) r a (cross L x y) -
        regular L (beta L) r a (cross L x y)) := good_enough a hr hr' (fun L => cross_growth L x y)
    simpa only [J,f,div_eq_mul_inv,zero_mul,Function.comp_apply,sub_mul] using
      hb.tendsto.mul (tendsto_inv_atTop_zero.comp beta_top)
  have hf : Tendsto (fun L => f L - -mobility L r a * shape x y) atTop (𝓝 0) := by
    have hw : Tendsto (fun n => law n x y) atTop (𝓝 (shape x y)) := mean_pair_limit hx hy
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hw (ε/160) (by positivity))
    filter_upwards [eventually_ge_atTop n,second_small 5,
      period_top.eventually (eventually_ge_atTop (3528/ε))] with L hL hl hp
    have ht : (0:ℝ) < period L := Nat.cast_pos.mpr (period_pos _)
    have hu : 882*((period L:ℝ)^4 / (period L:ℝ)^5) ≤ ε/4 := by
      rw [show 882*((period L:ℝ)^4 / (period L:ℝ)^5) = 882 / period L by field_simp]
      rw [div_le_iff₀ ht];rw [div_le_iff₀ hε] at hp;linarith only [hp]
    rw [Real.dist_eq,sub_zero]
    unfold f mobility
    rw [regular_eq L (beta_pos L).le r a (cross_growth L x y),pool_div,pool_scale]
    refine lt_of_le_of_lt (pool_error (beta_pos L).le r (half_pos hε).le ?_) (half_lt_self hε)
    intro w
    have h : Fits w (pop w) := rfl
    have hx' := (mean_close hl h a x y).trans hu
    have hy' := hn _ (hL.trans (pop_ge w))
    rw [Real.dist_eq] at hy'
    refine (abs_sub_le _ _ _).trans ((add_le_add hx' ?_).trans_eq (show ε/4+40*(ε/160) = ε/2 by ring))
    rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg
      ((show (0:ℝ) ≤ 1/2000000 by norm_num).trans (diffusivity_bounds h a).1)]
    exact mul_le_mul (diffusivity_bounds h a).2 hy'.le (abs_nonneg _) (by norm_num)
  simpa only [sub_add_sub_cancel,add_zero] using he.add hf

theorem row_cancel (L : ℕ) (t r : ℝ) (a : Bool) (x : ℝ) :
    J L t r a x 0 = -I L t r a x := by
  have hs (s : State L) (N k : ℕ) :
      slice s N a (cross L x 0) k = -slice s N a (single L x) k := by
    rw [← slice_neg]
    refine slice_congr s N a k fun p X r h => ?_
    simp only [cross,Pi.neg_apply,single,all_long,← mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun C hC => ?_
    rw [sum_erase_eq_sub (long_mem hC),total_wind a h]
    ring
  have he : layer L t r a (cross L x 0) = fun k => -layer L t r a (single L x) k := by
    funext k; simp only [layer,hs,mul_neg,sum_neg_distrib]
  rw [I,J,average,average,he,tsum_neg,neg_div]

theorem single_limit (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (hx : 0 ≤ x) :
    Tendsto (fun L => I L (beta L) r a x / beta L - mobility L r a * shape x 0)
      atTop (𝓝 0) := by
  have he := (cross_limit hr hr' a hx le_rfl).neg
  rw [neg_zero] at he
  refine he.congr' (Eventually.of_forall fun L => ?_)
  rw [row_cancel];ring

end Cycles.Mark
