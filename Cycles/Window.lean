module

public import Cycles.Census

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Rank

variable {N : ℕ} {a b : ℝ}

theorem cut_lo (a : ℝ) (N : ℕ) : a * N ≤ (cut a N:ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem cut_hi (ha : 0 ≤ a) (N : ℕ) : (cut a N:ℝ) ≤ a * N + 1 := by
  simp only [cut,Nat.cast_max,Nat.cast_one]
  exact max_le (by linarith [mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) N)])
    (Nat.ceil_lt_add_one (mul_nonneg ha (Nat.cast_nonneg _))).le

theorem cut_le (ha : a ≤ 1) (hn : 0 < N) : cut a N ≤ N :=
  max_le hn (Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) ha))

theorem cut_limit (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (cut a n:ℝ) / n) atTop (𝓝 a) := by
  have ht := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb : Tendsto (fun n : ℕ => a + (n:ℝ)⁻¹) atTop (𝓝 a) := by
    simpa using ht.const_add a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (cut_lo _ _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_iff₀ hp).mpr
  rw [add_mul,inv_mul_cancel₀ hp.ne']
  exact cut_hi ha n

theorem mean_fraction_limit (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun n : ℕ => mean n (fun π => fraction π a)) atTop (𝓝 (1-a)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he := (ht.const_add 1).sub (cut_limit ha)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [mean_fraction,Nat.cast_sub ((cut_le ha' hn).trans (Nat.le_succ _)),Nat.cast_succ]
  field_simp

theorem mean_pair_limit (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => mean n (fun π => pairMass π a b) / ((n:ℝ)*(n-1:ℝ)))
      atTop (𝓝 ((max 0 (1-a-b))^2/2)) := by
  let t := fun n => n+2-cut a n-cut b n
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => (t n:ℝ) / n) atTop (𝓝 (max 0 (1-a-b))) := by
    have hs := (((ht.const_mul 2).const_add 1).sub (cut_limit ha)).sub (cut_limit hb)
    rw [mul_zero,add_zero] at hs
    refine (tendsto_const_nhds.max hs).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hw : (t n:ℝ) = max 0 ((n:ℝ)+2-cut a n-cut b n) := by
      unfold t
      by_cases h : cut a n + cut b n ≤ n+2
      · rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
        push_cast
        exact (max_eq_right (by linarith [show (cut a n:ℝ) + cut b n ≤ n+2 by exact_mod_cast h])).symm
      · rw [show n+2-cut a n-cut b n=0 by omega,Nat.cast_zero]
        exact (max_eq_left (by linarith [show (n:ℝ)+2 < cut a n + cut b n by exact_mod_cast lt_of_not_ge h])).symm
    rw [hw,← max_div_div_right hp.le,zero_div]
    congr 1
    field_simp
  have hl := ((he.mul (he.sub ht)).div (ht.const_sub 1) (by norm_num)).div_const 2
  rw [sub_zero,sub_zero,div_one,← sq] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have hp0 : (0:ℝ) < n := by linarith
  have hp1 : (n:ℝ)-1 ≠ 0 := by linarith
  simp only [Pi.div_apply,mean_pair,tri,t]
  have h1 : 1 - (n:ℝ)⁻¹ = ((n:ℝ)-1)/n := by field_simp
  rw [h1]
  field_simp

end Cycles.Rank
