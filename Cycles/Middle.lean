module

public import Cycles.Jump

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

def dropLog (n k : ℕ) := -4 * log (stepZ n 0 k)

theorem drop_step (hk : k+1 < n) :
    dropLog n k = dropLog n (k+1) + 4*log (jumpZ n 0 (k+1)) := by
  rw [dropLog,dropLog,step_succ,log_mul (step_pos (by omega : k < n)).ne'
    (jump_pos (by omega) hk).ne']
  ring

theorem center (hm : 1 ≤ m) (hn : n = 2*(m+1)) :
    dropLog n m = 2*log (jumpZ n 0 (m+1)) := by
  have h := spatial_reflect (k := m) hm (by omega : m < n)
  rw [show n-m = m+2 by omega,spatial_step (m+1),spatial_step m,← mul_assoc] at h
  have he : stepZ n 0 (m+1) * stepZ n 0 m = 1 :=
    mul_right_cancel₀ (spatial_pos (by omega : m ≤ n)).ne' (h.symm.trans (one_mul _).symm)
  have hl := congrArg log he
  rw [log_mul (step_pos (by omega : m+1 < n)).ne' (step_pos (by omega : m < n)).ne',
    log_one] at hl
  have ht := drop_step (by omega : m+1 < n)
  unfold dropLog at *
  linarith only [hl,ht]

theorem diff_inv {x : ℝ} (hx : 0 < x) : 1/x - 1/(x+1) = 1/(x*(x+1)) := by
  field_simp;ring

theorem drop_low (hm : 1 ≤ m) (hn : n = 2*(m+1)) (hk : k ≤ m) :
    1/((k:ℝ)+1) - 1/((m:ℝ)+1) ≤ dropLog n k := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have h := jump_log_low (by omega : 1 ≤ m+1) (by omega : 2*(m+1) ≤ n)
    rw [sub_self,center hm hn]
    linarith only [h,show (0:ℝ) ≤ 1/(((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+1)) by positivity]
  | of_succ k hk ih =>
    have h := jump_log_low (by omega : 1 ≤ k+1) (by omega : 2*(k+1) ≤ n)
    rw [drop_step (by omega)]
    rw [Nat.cast_succ] at h ih
    linarith only [h,ih,diff_inv (by positivity : 0 < (k:ℝ)+1)]

theorem drop_high (hm : 1 ≤ m) (hn : n = 2*(m+1)) (hk : k ≤ m) (hk' : 1 ≤ k) :
    dropLog n k ≤ 1/(k:ℝ) + ((m:ℝ)+1-k)*(128/(n:ℝ)^2) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have ht : 0 < (m:ℝ) := by exact_mod_cast hm
    have h := jump_log_high (by omega : 2 ≤ m+1) (by omega : 2*(m+1) ≤ n)
    rw [Nat.cast_succ,add_sub_cancel_right,mul_comm ((m:ℝ)+1),← diff_inv ht] at h
    rw [center hm hn]
    linarith only [h,show (0:ℝ) ≤ 1/((m:ℝ)+1) by positivity,show (0:ℝ) ≤ 1/m by positivity,
      show (0:ℝ) ≤ 128/(n:ℝ)^2 by positivity]
  | of_succ k hk ih =>
    have ht : 0 < (k:ℝ) := by exact_mod_cast hk'
    have h := jump_log_high (by omega : 2 ≤ k+1) (by omega : 2*(k+1) ≤ n)
    rw [drop_step (by omega)]
    specialize ih (by omega)
    rw [Nat.cast_succ] at h ih
    rw [add_sub_cancel_right,mul_comm ((k:ℝ)+1),← diff_inv ht] at h
    linarith only [h,ih]

end Cycles.Spin
