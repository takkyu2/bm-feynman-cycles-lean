module

public import Cycles.Transport

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

open Real
variable {m r : ℕ}

omit [NeZero n] in
theorem sqrt_telescopic (k : ℕ) :
    1 / sqrt ((k:ℝ)+1) ≤ 2 * (sqrt ((k:ℝ)+1) - sqrt k) := by
  have h : 0 < sqrt ((k:ℝ)+1) := by positivity
  rw [div_le_iff₀ h]
  have ha := sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)
  have hb := sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [sq_nonneg (sqrt ((k:ℝ)+1) - sqrt k),ha,hb]

theorem space_sum (hr : 1 ≤ r) (hn : n = 2*(r+1)) (hm : 2*m ≤ r+1) :
    ∑ j ∈ range m, Spin.spatial n (2*j) ^ 2 ≤ 2 * exp 1 * sqrt (m:ℝ) := by
  have hx (j : ℕ) (hj : j ∈ range m) :
      Spin.spatial n (2*j)^2 ≤ 2 * exp 1 * (sqrt ((j:ℝ)+1)-sqrt j) := by
    have hl := mem_range.mp hj
    have ha := (spatial_four hr hn (by omega : 2*j ≤ r+1)).2
    have hh : Spin.spatial n (2*j)^2 ≤ exp 1 / sqrt ((j:ℝ)+1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow,Real.sq_sqrt (by positivity),← pow_mul]
      refine ha.trans ?_
      gcongr
      · nlinarith only [Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)]
      linarith [(Nat.cast_nonneg (α:=ℝ) j)]
    rw [div_eq_mul_one_div] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (sqrt_telescopic j) (exp_pos 1).le]
  refine (sum_le_sum hx).trans_eq ?_
  simp only [← Finset.mul_sum,← Nat.cast_succ]
  rw [sum_range_sub (fun j => sqrt (j:ℝ)),Nat.cast_zero,sqrt_zero,sub_zero]

def evCorr (u : Vec (Fin n)) (t : ℝ) (a b : ℕ) :=
  correlation u (evenPoint n a) (evenPoint n b) t

def evSum (u : Vec (Fin n)) (t : ℝ) (m : ℕ) :=
  ∑ a ∈ range m, ∑ b ∈ range m, evCorr u t a b

theorem Ground.sum_tri (hu : Ground n u) (hm : 2*m ≤ n) :
    (∑ a ∈ range m, ∑ b ∈ range m, evCorr u 0 a b ^ 2) ≤
      2 * m * ∑ a ∈ range m, Spin.spatial n (2*a) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ∑ a ∈ range (m+1), evCorr u 0 a m ^ 2 =
        ∑ j ∈ range (m+1), Spin.spatial n (2*j)^2 := by
      conv_rhs => rw [← sum_range_reflect _ (m+1)]
      refine sum_congr rfl fun a ha => ?_
      have hl := mem_range.mp ha
      rw [evCorr,hu.even_pair (by omega : a ≤ m),hu.initial (by omega),
        show m+1-1-a = m-a by omega]
    have h₁ : (∑ a ∈ range m, evCorr u 0 a m ^ 2) ≤
        ∑ j ∈ range (m+1), Spin.spatial n (2*j)^2 := by
      rw [← h,sum_range_succ];exact le_add_of_nonneg_right (sq_nonneg _)
    have h₂ := ih (by omega)
    have h₃ (a : ℕ) : evCorr u 0 m a = evCorr u 0 a m := sym_corr _ _ _ _
    rw [sum_range_succ]
    simp_rw [h₃]
    rw [h]
    simp_rw [sum_range_succ (fun b => evCorr u 0 _ b ^ 2)]
    rw [sum_add_distrib,Nat.cast_succ]
    refine le_trans (add_le_add (add_le_add h₂ h₁) le_rfl) ?_
    rw [sum_range_succ]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg (Spin.spatial n (2*m)))]

end Cycles.Spin
