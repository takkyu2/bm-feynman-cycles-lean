module

public import Cycles.Temporal

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

open Real

theorem abs_multiple (x : ℝ) (k : ℕ) : |sin (k*x)| ≤ k*|sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem sin_error {x : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ sin x) : x^2 - sin x ^ 2 ≤ x^4 := by
  by_cases he : x ≤ 1
  · have h := (abs_le.mp (Real.sin_bound (by rwa [abs_of_nonneg hx]))).1
    rw [abs_of_nonneg hx] at h
    have hm : x - sin x ≤ x^3/2 := by
      linarith only [h,pow_le_pow_of_le_one hx he (show 3 ≤ 5 by decide),pow_nonneg hx 3]
    have hu : x + sin x ≤ 2*x := by linarith only [sin_le hx]
    linarith only [mul_le_mul hm hu (by positivity) (by positivity)]
  linarith only [sq_nonneg (sin x),pow_le_pow_right₀ (le_of_not_ge he) (by decide : 2 ≤ 4)]

theorem inv_sin_sq {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) :
    1/(sin x)^2 ≤ 1/x^2 + 4 := by
  have hs := mul_le_sin hx.le hx'
  have hp := Real.pi_pos
  have ht : x ≤ 2*sin x := by
    have hh : 1/2 ≤ 2/π := by rw [le_div_iff₀ hp];linarith only [pi_lt_four]
    linarith only [hs,mul_le_mul_of_nonneg_right hh hx.le]
  have hu : 0 < sin x := by linarith only [ht,hx]
  field_simp
  linarith only [sin_error hx.le hu.le,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hx.le ht 2) (sq_nonneg x)]

def notch (n j : ℕ) := (arc n 1)^2 / sin (j * mesh n)^2

variable [NeZero n] {j : ℕ}

theorem arc_unit (n : ℕ) : arc n 1 = sin (mesh n/2) := by
  rw [arc,kernelZ,theta,Nat.cast_one];congr 1;ring

theorem half_range (hj : 1 ≤ j) (hn : 2*j ≤ n) :
    0 < j * mesh n ∧ j * mesh n ≤ π/2 := by
  have h : (2:ℝ)*j ≤ n := by exact_mod_cast hn
  exact ⟨mul_pos (by exact_mod_cast hj) (mesh_pos _),by
    linarith only [mul_le_mul_of_nonneg_right h (mesh_pos n).le,full n]⟩

theorem notch_lower (hj : 1 ≤ j) (hn : 2*j ≤ n) :
    1/(4*(j:ℝ)^2) ≤ notch n j := by
  have h := half_range hj hn
  have hs := sin_pos_of_pos_of_lt_pi h.1 (by linarith only [h.2,pi_pos])
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have ha := abs_multiple (mesh n/2) (2*j)
  rw [Nat.cast_mul,Nat.cast_ofNat,show 2*(j:ℝ)*(mesh n/2) = j*mesh n by ring,← arc_unit,
    abs_of_pos hs,abs_of_pos (arc_pos (by decide : 1 ≤ 1) (NeZero.pos n))] at ha
  rw [notch,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ hs.le ha 2]

theorem notch_upper (hj : 1 ≤ j) (hn : 2*j ≤ n) :
    notch n j ≤ 1/(4*(j:ℝ)^2) + 16/(n:ℝ)^2 ∧ notch n j ≤ 1/(j:ℝ)^2 := by
  have h := half_range hj hn
  have ht := count_pos n
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hm := mesh_pos n
  have hs : 0 < sin (j*mesh n) := sin_pos_of_pos_of_lt_pi h.1 (by linarith only [h.2,pi_pos])
  have hu : arc n 1 ≤ mesh n/2 := by rw [arc_unit];exact sin_le (by positivity)
  have hl : notch n j ≤ (mesh n/2)^2 * (1 / sin (j*mesh n)^2) := by
    rw [notch,← mul_div_assoc,mul_one];gcongr
    exact (arc_pos (by decide) (NeZero.pos n)).le
  constructor
  · refine hl.trans ((mul_le_mul_of_nonneg_left (inv_sin_sq h.1 h.2)
      (sq_nonneg _)).trans ?_)
    rw [mul_add,show (mesh n/2)^2*(1/(j*mesh n)^2) = 1/(4*(j:ℝ)^2) by field_simp;norm_num]
    apply add_le_add_right
    have hw : mesh n ≤ 4/(n:ℝ) := div_le_div_of_nonneg_right pi_lt_four.le ht.le
    have hb := pow_le_pow_left₀ hm.le hw 2
    rw [div_pow,show (4:ℝ)^2 = 16 by norm_num] at hb
    linarith only [hb]
  have hv : j*mesh n/2 ≤ sin (j*mesh n) := by
    have hh : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos];linarith only [pi_lt_four]
    linarith only [mul_le_sin h.1.le h.2,mul_le_mul_of_nonneg_right hh h.1.le]
  refine hl.trans ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) hv 2]

end Cycles.Spin
