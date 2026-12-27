module

public import Cycles.Notch
public import Cycles.Shift

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

open Real
variable [NeZero n]

variable {j : ℕ}

theorem jump_pos (hj : 1 ≤ j) (hn : j < n) : 0 < jumpZ n 0 j := by
  cases j with
  | zero => omega
  | succ k =>
    rw [jump_zero]
    have ha := arc_pos (by omega : 1 ≤ k+1) (le_of_lt hn)
    have hb := arc_pos (by omega : 1 ≤ k+2) hn
    have ht : (k:ℝ)+1 < n := by exact_mod_cast hn
    have h := sin_pos_of_pos_of_lt_pi (mul_pos (by positivity : 0 < (k:ℝ)+1) (mesh_pos n))
      ((mul_lt_mul_of_pos_right ht (mesh_pos n)).trans_eq (full n))
    positivity

theorem step_pos (hk : k < n) : 0 < stepZ n 0 k := by
  rw [stepZ,entryZ,Int.cast_zero,← show arc n 1 = kernelZ n 0 by simp [arc]]
  exact mul_pos (div_pos one_pos (mul_pos (count_pos _) (arc_pos le_rfl (NeZero.pos n))))
    (prod_pos fun j hj => jump_pos (by omega) (by have := mem_range.mp hj;omega) )

theorem spatial_pos (hk : k ≤ n) : 0 < spatial n k := by
  induction k with
  | zero => rw [spatial,det_fin_zero];exact one_pos
  | succ k ih => rw [spatial_step];exact mul_pos (step_pos hk) (ih (by omega))

theorem jump_inv (hj : 1 ≤ j) (hn : j < n) : (jumpZ n 0 j)⁻¹ = 1-notch n j := by
  have h : 0 < sin ((j:ℝ)*mesh n) := by
    apply sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast hj) (mesh_pos _))
    exact (mul_lt_mul_of_pos_right (by exact_mod_cast hn) (mesh_pos n)).trans_eq (full n)
  have hm := kernel_pivot n 0 j j
  rw [zero_add,sub_self,neg_mul] at hm
  rw [jumpZ,Int.cast_zero,zero_add,inv_div,notch,show arc n 1 = kernelZ n 0 by simp [arc]]
  rw [div_eq_iff (neg_ne_zero.mpr (pow_ne_zero 2 h.ne')),sub_mul,one_mul,
    div_mul_eq_mul_div,mul_neg,neg_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h.ne')]
  linarith only [hm]

theorem jump_log_low (hj : 1 ≤ j) (hn : 2*j ≤ n) :
    1/((j:ℝ)*(j+1:ℝ)) ≤ 4 * log (jumpZ n 0 j) := by
  have hp : j < n := by omega
  have hh := Real.one_sub_inv_le_log_of_pos (jump_pos hj hp)
  rw [jump_inv hj hp] at hh
  have ht : 0 < (j:ℝ) := by exact_mod_cast hj
  have he : 1/((j:ℝ)*(j+1:ℝ)) ≤ 4*(1/(4*(j:ℝ)^2)) := by field_simp;linarith
  linarith only [he,hh,notch_lower hj hn]

theorem log_control {x a b : ℝ} (hx : 0 < x) (ha' : a ≤ 1/4)
    (hb : 0 ≤ b) (hs : 1 - x⁻¹ ≤ a+b) (ht : 1-x⁻¹ ≤ 1/4) :
    4*log x ≤ 4*a/(1-a)+8*b := by
  have hx' : x ≤ 4/3 := by
    have he : (3:ℝ)/4 ≤ x⁻¹ := by linarith
    rw [← one_div,le_div_iff₀ hx] at he; linarith
  have hh := mul_le_mul_of_nonneg_left hs hx.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hx.ne'] at hh
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith)]
  linarith only [hh,mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx)
    (by linarith : 0 ≤ 1-a),mul_le_mul_of_nonneg_right hx' hb,
    mul_le_mul_of_nonneg_right ha' hb,hb]

theorem jump_log_high (hj : 2 ≤ j) (hn : 2*j ≤ n) :
    4 * log (jumpZ n 0 j) ≤ 1/((j:ℝ)*(j-1:ℝ)) + 128/(n:ℝ)^2 := by
  have hp : j < n := by omega
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have ht' : 0 < (j:ℝ) := by linarith
  have h₂ : 1/(j:ℝ)^2 ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h₃ : 1/(4*(j:ℝ)^2) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h := notch_upper (by omega : 1 ≤ j) hn
  have he := jump_inv (by omega : 1 ≤ j) hp
  have hc := log_control (jump_pos (by omega : 1 ≤ j) hp) h₃
    (by positivity : 0 ≤ 16/(n:ℝ)^2) (by rw [he,sub_sub_cancel];exact h.1)
    (by rw [he,sub_sub_cancel];exact h.2.trans h₂)
  refine hc.trans (add_le_add ?_ (by ring_nf;exact le_rfl))
  rw [div_le_div_iff₀ (by linarith) (mul_pos ht' (by linarith))]
  field_simp
  nlinarith

end Cycles.Spin
