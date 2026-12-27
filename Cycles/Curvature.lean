module

public import Cycles.Power

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

open Real
variable [NeZero n]

theorem arc_ge (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (k:ℝ) ≤ n * arc n k := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (2:ℝ)*k ≤ n := by exact_mod_cast hn
  have hp := pi_pos
  rw [arc,kernelZ,theta]
  have hx : (k-1+1/2:ℝ) * mesh n ≤ π/2 := by
    linarith only [mul_le_mul_of_nonneg_right hu (mesh_pos n).le,full n,mesh_pos n]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_sin (mul_nonneg (by linarith only [ht])
    (mesh_pos n).le) hx) (count_pos n).le)
  rw [mesh];have h := count_pos n;field_simp;linarith only [ht]

theorem arc_ge' (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (k:ℝ) ≤ n * arc n (k+1) := by
  by_cases h : 2*(k+1) ≤ n
  · exact le_trans (by simp : (k:ℝ) ≤ ((k+1:ℕ):ℝ)) (arc_ge (by omega) h)
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (2:ℝ)*k ≤ n := by exact_mod_cast hn
  have hv : (n:ℝ) ≤ 2*k+1 := by exact_mod_cast (show n ≤ 2*k+1 by omega)
  rw [arc_succ,kernelZ,theta,← Real.sin_pi_sub]
  have hx : π - ((k:ℝ)+1/2)*mesh n ≤ π/2 := by
    linarith only [mul_le_mul_of_nonneg_right hv (mesh_pos n).le,full n,mesh_pos n]
  have hy : 0 ≤ π - ((k:ℝ)+1/2)*mesh n := by
    linarith only [mul_le_mul_of_nonneg_right hu (mesh_pos n).le,full n,
      mul_le_mul_of_nonneg_right ht (mesh_pos n).le,mesh_pos n]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_sin hy hx) (count_pos n).le)
  rw [mesh];have ht' := count_pos n;have hp := pi_pos;field_simp;linarith only [hu,ht]

theorem arc_small (n : ℕ) [NeZero n] : (n:ℝ)*arc n 1 ≤ 2 := by
  have hu : arc n 1 ≤ mesh n/2 := by rw [arc_unit];exact sin_le (half_pos (mesh_pos n)).le
  linarith only [mul_le_mul_of_nonneg_left hu (count_pos n).le,full n,pi_lt_four]

theorem temporal_bound (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    |temporal n k| ≤ 4/(k:ℝ)^2 * spatial n k := by
  have ht : 0 < (k:ℝ) := by exact_mod_cast hk
  have hs := spatial_pos (by omega : k ≤ n)
  have hu := arc_pos hk (by omega : k ≤ n)
  have hv := arc_pos (j := k+1) (by omega) (by omega : k+1 ≤ n)
  have hw := count_pos n
  rw [temporal_ratio,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (mul_pos hu hv),abs_of_pos hs]
  apply mul_le_mul_of_nonneg_right _ hs.le
  rw [div_le_div_iff₀ (mul_pos hu hv) (sq_pos_of_pos ht)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw)
  have hp := pow_le_pow_left₀ (mul_pos hw (arc_pos le_rfl (NeZero.pos n))).le (arc_small n) 2
  linarith only [mul_le_mul hp (show (k:ℝ)^2 ≤ (n*arc n k) * (n*arc n (k+1)) by
    rw [sq]; exact mul_le_mul (arc_ge hk hn) (arc_ge' hk hn) ht.le (by positivity))
    (sq_nonneg _) (sq_nonneg _)]

end Cycles.Spin
