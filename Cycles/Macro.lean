module

public import Cycles.Opposite

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

open scoped ComplexConjugate
open CForm (n2 unit)
variable {t s z : ℝ} {p : Perm N}

variable {C D : Finset (Fin N)} {r x y : ℝ} {m : ℕ}

def Prepared (L : ℕ) (z : ℝ) :=
  Late L ∧ Accurate L 1 ∧ blur L ≤ z^3 ∧ 1/(period L:ℝ) ≤ z

theorem prepared (hz : 0 < z) : ∀ᶠ L in atTop, Prepared L z := by
  filter_upwards [eventually_late,second_small 1,blur_rapid.tendsto.eventually
    (ge_mem_nhds (pow_pos hz 3)),period_top.eventually (eventually_ge_atTop (1/z))]
    with L hl hs hb ht
  exact ⟨hl,hs,hb,(div_le_iff₀ (Nat.cast_pos.mpr (period_pos L))).mpr
    (by rw [div_le_iff₀ hz] at ht;linarith only [ht])⟩

theorem Prepared.loss_small (hl : Prepared L z) (h : Fits w N) (a : Bool)
    (hc : C ∈ cycles p) (hz : 0 < z) (hz' : z ≤ 1) :
    loss w a p (mark C) z ≤ 1002*z^3 := by
  have ht := (abs_le.mp (loss_approx hl.1 h a (mark_bd C) (mark_orbit hc) hz hz')).2
  have hh := (abs_le.mp (hl.2.1 h a (mark_bd C) (mark_orbit hc))).2
  rw [pow_one] at hh
  linarith only [ht,hl.2.2.1,mul_le_mul_of_nonneg_left (hh.trans hl.2.2.2) (sq_nonneg z),
    pow_nonneg hz.le 3]

theorem macro_product (h : Fits w N) (a : Bool) (hc : C ∈ long p x) (hd : D ∈ long p x)
    (hx : 0 ≤ x) :
    x^2/2000000 ≤ diffusivity w N a * ((C.card:ℝ)*D.card) / ((N:ℝ)*(N-1:ℝ)) := by
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast h.two
  have hu : 0 < (N:ℝ) := by linarith only [hn]
  have hv : 0 < (N:ℝ)-1 := by linarith only [hn]
  have hc' := (cut_lo x N).trans (Nat.cast_le.mpr (mem_filter.mp hc).2)
  have hd' := (cut_lo x N).trans (Nat.cast_le.mpr (mem_filter.mp hd).2)
  rw [le_div_iff₀ (mul_pos hu hv)]
  calc
    _ ≤ x^2/2000000 * (N*(N:ℝ)) := by gcongr;linarith
    _ = 1/2000000 * (x*N * (x*N)) := by ring
    _ ≤ _ := mul_le_mul (diffusivity_bounds h a).1 (mul_le_mul hc' hd' (by positivity)
      (Nat.cast_nonneg _)) (by positivity)
      ((show (0:ℝ) ≤ 1/2000000 by norm_num).trans (diffusivity_bounds h a).1)

theorem Prepared.pair_lower (hl : Prepared L z) (h : Fits w N) (a : Bool)
    (hc : C ∈ long p x) (hd : D ∈ long p x) (hne : D ≠ C)
    (hx : 0 ≤ x) (hz : 0 < z) (hz' : z ≤ 1) (hs : 100000*z ≤ x^2/2000000) :
    z^3 ≤ obs w (beta L) a p (opposed L x (z^2) N p) := by
  have hv : product w a p C D ≤ -90000*z := by
    have hh := (abs_le.mp (Accurate.product_close hl.2.1 h a (long_mem hc) (long_mem hd) hne)).2
    rw [pow_one,neg_mul,neg_div] at hh
    linarith only [hh,macro_product h a hc hd hx,hl.2.2.2,hs,hz]
  have he := truncated w a hc hd hne hz
  have ht := hl.1.bound h p
  linarith only [he,mul_le_mul_of_nonneg_left hv (sq_nonneg z),
    mul_le_mul_of_nonneg_left ht (pow_nonneg hz.le 3),
    hl.loss_small h a (long_mem hc) hz hz',hl.loss_small h a (long_mem hd) hz hz',
    pow_nonneg hz.le 3]

end Cycles.Mark
