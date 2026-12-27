module

public import Cycles.TimeMean

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

open Real
variable {r m : ℕ}

theorem fourth_plus (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h : (a+b)^2 ≤ 2*(a^2+b^2) := by linarith only [sq_nonneg (a-b)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (a^2-b^2)]

def decayConstant := 4096 * (exp 1)^2

theorem decay_one : 4096 ≤ decayConstant := by
  unfold decayConstant;nlinarith only [one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)]

theorem Ground.recur (hu : Ground n u) (hr : 1 ≤ r) (hn : n = 2*(r+1)) (hm : 0 < m)
    (hm' : 2*m ≤ r+1) (ht : 8*(m:ℝ) ≤ t) :
    G u 0 t ^ 4 ≤ 128 * (exp 1)^2 / m + G u 0 (t/2)^4/512 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh : (evSum u 0 m / (m:ℝ)^2)^4 ≤ 16 * (exp 1)^2 / m := by
    rw [div_pow,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right (hu.mean_static hr hn hm') hp.le]
  refine (pow_le_pow_left₀ (hu.G_nonneg _) (hu.mean_relax hm ht) 4).trans
    ((fourth_plus _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  ring

theorem Ground.decay (hu : Ground n u) (hr : 1 ≤ r) (hn : n = 2*(r+1))
    (ht : 0 ≤ t) (hmax : t ≤ n) :
    t * G u 0 t ^ 4 ≤ decayConstant := by
  suffices hh : ∀ p : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ n → s ≤ p → s * G u 0 s ^ 4 ≤ decayConstant from
    hh n t ht hmax hmax
  intro p
  induction p with
  | zero =>
    intro s hs _ hs';rw [Nat.cast_zero] at hs'
    rw [le_antisymm hs' hs,zero_mul];exact le_trans (by norm_num) decay_one
  | succ p ih =>
    intro s hs hsn hsp
    rw [Nat.cast_succ] at hsp
    rcases le_or_gt s 16 with hb|hb
    · have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu.G_nonneg _) (hu.G_one hs) 4) hs
      linarith only [ha,hb,decay_one]
    let k := ⌊s/8⌋₊
    have hk : (k:ℝ) ≤ s/8 := Nat.floor_le (by positivity)
    have hl : s/8 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hp : 0 < (k:ℝ) := by linarith
    have hx : (n:ℝ) = 2*((r:ℝ)+1) := by exact_mod_cast hn
    have hm : 2*k ≤ r+1 := by
      exact_mod_cast (show 2*(k:ℝ) ≤ r+1 by linarith)
    have hc := hu.recur hr hn (Nat.cast_pos.mp hp) hm (by linarith : 8*(k:ℝ) ≤ s)
    have ha := ih (s/2) (by positivity) (by linarith) (by linarith)
    have hd : s * (128 * (exp 1)^2 / k) ≤ decayConstant / 2 := by
      unfold decayConstant
      rw [← mul_div_assoc,div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right (show s ≤ 16*k by linarith) (sq_nonneg (exp 1))]
    linarith only [ha,hd,decay_one,mul_le_mul_of_nonneg_left hc hs]

theorem Ground.time_four (hu : Ground n u) (hr : 1 ≤ r) (hn : n = 2*(r+1))
    (k : ℕ) (ht : 0 < t) (hmax : t ≤ n) : G u k t ^ 4 ≤ decayConstant / t := by
  have h := pow_le_pow_left₀ (abs_nonneg (G u k t)) (hu.G_le_diag _ _ t) 4
  rw [Even.pow_abs (by decide : Even 4)] at h
  refine h.trans ((le_div_iff₀ ht).mpr ?_)
  rw [mul_comm];exact hu.decay hr hn ht.le hmax

end Cycles.Spin
