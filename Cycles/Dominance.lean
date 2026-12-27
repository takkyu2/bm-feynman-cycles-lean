module

public import Cycles.Block

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Polar

open Real Matrix
variable {n : ℕ} [NeZero n]

def variation (n : ℕ) (r : ℝ) :=
  if theta n r ≤ π/2 then cosec n r - 1 else 1 - cosec n r

theorem first (n : ℕ) [NeZero n] : 0 < theta n 0 ∧ theta n 0 ≤ π/2 := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have h := le_of_eq (full n)
  unfold theta
  constructor
  · exact mul_pos (by norm_num) (mesh_pos _)
  linarith only [h,mul_le_mul_of_nonneg_right hr (mesh_pos n).le]

theorem last (n : ℕ) [NeZero n] : theta n (n-1:ℝ) = π - theta n 0 := by
  simp only [theta];linear_combination full n

theorem variation_last (n : ℕ) [NeZero n] : variation n (n-1:ℝ) = -variation n 0 := by
  simp only [variation,cosec,last,sin_pi_sub,ite_eq_left (first n).2]
  split
  · rename_i h
    rw [show theta n 0 = π/2 by linarith [(first n).2],sin_pi_div_two]
    norm_num
  ring

theorem cosec_ge {x : ℝ} (hx : 0 < x) (hx' : x < π) : 1 ≤ (sin x)⁻¹ :=
  one_le_inv₀ (sin_pos_of_pos_of_lt_pi hx hx') |>.mpr (sin_le_one _)

theorem cosec_step (k : ℕ) (hk : k+1 < n) :
    |cosec n ((k:ℝ)+1) - cosec n k| ≤ variation n k - variation n ((k:ℝ)+1) := by
  have hx := theta_range (n:=n) (r := k) (by positivity) (by exact_mod_cast hk.le)
  have hy := theta_range (n:=n) (r := (k:ℝ)+1) (by positivity) (by exact_mod_cast hk)
  have hxy : theta n k ≤ theta n ((k:ℝ)+1) :=
    mul_le_mul_of_nonneg_right (by linarith) (mesh_pos n).le
  unfold variation cosec
  by_cases h : theta n k ≤ π/2
  · rw [ite_eq_left h]
    split
    · rename_i h'
      have hh := inv_anti₀ (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
        (sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1,pi_pos]) h' hxy)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hh := cosec_ge hx.1 hx.2
    have hh' := cosec_ge hy.1 hy.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [ite_eq_right h,ite_eq_right (show ¬theta n (k+1:ℝ) ≤ π/2 by linarith)]
  have hh : sin (theta n (k+1:ℝ)) ≤ sin (theta n k) := by
    rw [← sin_pi_sub,← sin_pi_sub (theta n k)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hy.2,pi_pos]) (by linarith) (by linarith)
  have ht := inv_anti₀ (sin_pos_of_pos_of_lt_pi hy.1 hy.2) hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem slope_step (k : ℕ) (hk : k+1 < n) :
    |slope n ((k:ℝ)+1) - slope n k| ≤ slope n k - slope n ((k:ℝ)+1) := by
  have hx := theta_range (n:=n) (r := k) (by positivity) (by exact_mod_cast hk.le)
  have hy := theta_range (n:=n) (r := (k:ℝ)+1) (by positivity) (by exact_mod_cast hk)
  have hxy : theta n k < theta n ((k:ℝ)+1) :=
    mul_lt_mul_of_pos_right (by linarith) (mesh_pos n)
  have he : slope n ((k:ℝ)+1) ≤ slope n k := by
    rw [slope,slope,div_le_div_iff₀ (sin_pos_of_pos_of_lt_pi hy.1 hy.2)
      (sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
    have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) (by linarith [hx.1,hy.2])
    rw [sin_sub] at hs
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]

theorem cosec_sum (i : Fin n) :
    (∑ j, |block (-1) (anti n) i j|) ≤ 2*block (-1) (anti n) i i - 2/n := by
  have h₀ : 0 < sin (theta n 0) := sin_pos_of_pos_of_lt_pi (first n).1 (by linarith [(first n).2,pi_pos])
  have he := sum_bound (n:=n) (cosec n) (variation n)
    (by simpa using cosec_odd n 0) (inv_pos.mpr h₀).le cosec_step (variation_last n)
  rw [variation,ite_eq_left (first n).2] at he
  rw [anti_diag]
  simp only [block_anti,abs_div,abs_of_pos (count_pos n),← sum_div]
  rw [sum_step (s:= -1) (f := cosec n) (by simp [cosec_add]) (by norm_num)]
  refine (div_le_div_of_nonneg_right he (count_pos n).le).trans_eq ?_
  ring

theorem slope_sum_bound (i : Fin n) :
    (∑ j, |block 1 (periodic n) i j|) ≤ 2*block 1 (periodic n) i i - 0 := by
  have h₀ : 0 < sin (theta n 0) := sin_pos_of_pos_of_lt_pi (first n).1 (by linarith [(first n).2,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (x := theta n 0) ⟨by linarith [(first n).1,pi_pos],(first n).2⟩
  have hl : slope n (n-1:ℝ) = -slope n 0 := by
    rw [slope,slope,last,sin_pi_sub,cos_pi_sub,neg_div]
  have he := sum_bound (n:=n) (slope n) (slope n)
    (by simpa using slope_odd n 0) (div_nonneg hc h₀.le) slope_step hl
  rw [per_diag]
  simp only [block_per,abs_div,abs_of_pos (count_pos n),← sum_div]
  rw [sum_step (s:=1) (f := slope n) (by simp [slope_add]) (by norm_num)]
  refine (div_le_div_of_nonneg_right he (count_pos n).le).trans_eq ?_
  ring

end Cycles.Polar
