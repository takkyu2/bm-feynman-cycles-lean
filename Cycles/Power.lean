module

public import Cycles.Middle

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

open Real
variable [NeZero n]

variable {m : ℕ}

omit [NeZero n] in
theorem log_change {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ 1/x := by
  have ht : 0 < (x+1)/x := by positivity
  rw [← log_div (by positivity) hx.ne']
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos ht),(log_le_sub_one_of_pos ht).trans ?_⟩
  · rw [inv_div];field_simp;linarith
  field_simp;linarith

theorem log_spatial (hk : k < n) :
    4*log (spatial n (k+1)) = 4*log (spatial n k) - dropLog n k := by
  rw [spatial_step,log_mul (step_pos hk).ne' (spatial_pos hk.le).ne',dropLog]
  ring

theorem step_start (n : ℕ) [NeZero n] : 1/2 ≤ stepZ n 0 0 := by
  have hh : (n:ℝ) * arc n 1 ≤ 2 := by
    have hu : arc n 1 ≤ mesh n/2 := by rw [arc_unit];exact sin_le (half_pos (mesh_pos n)).le
    linarith only [mul_le_mul_of_nonneg_left hu (count_pos n).le,full n,pi_lt_four]
  rw [stepZ,prod_range_zero,mul_one,entryZ,Int.cast_zero,
    ← show arc n 1 = kernelZ n 0 by simp [arc]]
  exact one_div_le_one_div_of_le (mul_pos (count_pos n) (arc_pos le_rfl (NeZero.pos n))) hh

theorem power_low (hm : 1 ≤ m) (hn : n = 2*(m+1)) (hk : k ≤ m+1) (hk' : 1 ≤ k) :
    -5 + 1/(k:ℝ) - k*(128/(n:ℝ)) ≤ 4 * log (spatial n k) + log k := by
  induction k,hk' using Nat.le_induction with
  | base =>
    have hh := step_start n
    have hp := (log_le_log (by norm_num : (0:ℝ) < 1/2) hh)
    rw [one_div,log_inv] at hp
    rw [spatial_step,show spatial n 0 = 1 from det_fin_zero,mul_one,Nat.cast_one,log_one]
    linarith only [hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      show (0:ℝ) ≤ 128/(n:ℝ) by positivity]
  | succ k h ih =>
    have ht : 0 < (k:ℝ) := by exact_mod_cast h
    have hp := drop_high hm hn (by omega : k ≤ m) h
    have he : ((m:ℝ)+1-k)*(128/(n:ℝ)^2) ≤ 128/(n:ℝ) := by
      have hv : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
      have hw := count_pos n
      field_simp;linarith only [ht,hv]
    rw [Nat.cast_succ,log_spatial (by omega)]
    linarith only [hp,he,(log_change ht).1,ih (by omega)]

theorem power_high (hm : 1 ≤ m) (hn : n = 2*(m+1)) (hk : k ≤ m+1) :
    4 * log (spatial n k) + log ((k:ℝ)+1) ≤ k/((m:ℝ)+1) := by
  induction k with
  | zero => simp [spatial]
  | succ k ih =>
    rw [log_spatial (by omega),Nat.cast_succ]
    have ht := drop_low hm hn (by omega : k ≤ m)
    linarith only [ht,(log_change (by positivity : 0 < (k:ℝ)+1)).2,
      ih (by omega),show ((k:ℝ)+1)/((m:ℝ)+1) = k/((m:ℝ)+1) + 1/((m:ℝ)+1) by ring]

theorem spatial_four (hm : 1 ≤ m) (hn : n = 2*(m+1)) (hk : k ≤ m+1) :
    Real.exp (-133) / ((k:ℝ)+1) ≤ spatial n k ^ 4 ∧
      spatial n k ^ 4 ≤ Real.exp 1 / ((k:ℝ)+1) := by
  have hp := spatial_pos (by omega : k ≤ n)
  have hx : 0 < (k:ℝ)+1 := by positivity
  rw [div_le_iff₀ hx,le_div_iff₀ hx,← log_le_log_iff (exp_pos _) (by positivity),
    ← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) hx.ne',
    log_pow,Nat.cast_ofNat,log_exp,log_exp]
  constructor
  · by_cases h : k = 0
    · subst k;norm_num [spatial]
    have ht : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have h₁ : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    have h₂ : (k:ℝ)*(128/(n:ℝ)) ≤ 128 := by
      rw [← mul_div_assoc,div_le_iff₀ (count_pos n)];linarith only [h₁]
    linarith only [h₂,power_low hm hn hk (by omega),log_le_log ht (le_add_of_nonneg_right
      (by norm_num : (0:ℝ) ≤ 1)),show (0:ℝ) ≤ 1/k by positivity]
  exact (power_high hm hn hk).trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))

theorem spatial_mono (hm : 1 ≤ m) (hn : n = 2*(m+1)) (hk : k ≤ m) :
    spatial n (k+1) ≤ spatial n k := by
  have hu : 1/((m:ℝ)+1) ≤ 1/((k:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have ht := drop_low hm hn hk
  rw [dropLog] at ht
  have he : stepZ n 0 k ≤ 1 :=
    (log_nonpos_iff (step_pos (by omega : k < n)).le).mp (by linarith only [ht,hu])
  rw [spatial_step];exact mul_le_of_le_one_left (spatial_pos (by omega : k ≤ n)).le he

end Cycles.Spin
