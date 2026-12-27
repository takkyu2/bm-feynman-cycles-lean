module

public import Mathlib

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Polar

open Real Matrix
variable {n : ℕ} [NeZero n]

def mesh (n : ℕ) : ℝ := π / n
def theta (n : ℕ) (r : ℝ) := (r + 1/2) * mesh n
def cosec (n : ℕ) (r : ℝ) := (sin (theta n r))⁻¹
def slope (n : ℕ) (r : ℝ) := cos (theta n r) / sin (theta n r)

theorem count_pos (n : ℕ) [NeZero n] : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
theorem mesh_pos (n : ℕ) [NeZero n] : 0 < mesh n := div_pos pi_pos (count_pos _)
theorem full (n : ℕ) [NeZero n] : n * mesh n = π := mul_div_cancel₀ _ (count_pos _).ne'

theorem theta_add (n : ℕ) [NeZero n] (r : ℝ) : theta n (r+n) = theta n r + π := by
  simp only [theta]
  linear_combination full n

theorem theta_neg (n : ℕ) (r : ℝ) : theta n (-r-1) = -theta n r := by unfold theta;ring

theorem theta_range {r : ℝ} (hr : 0 ≤ r) (hr' : r+1 ≤ n) :
    0 < theta n r ∧ theta n r < π := by
  rw [theta]
  exact ⟨mul_pos (by linarith) (mesh_pos n), (mul_lt_mul_of_pos_right
    (show r+1/2 < (n:ℝ) by linarith) (mesh_pos n)).trans_eq (full n)⟩

theorem theta_fin (i : Fin n) : 0 < theta n i.val ∧ theta n i.val < π :=
  theta_range (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)

theorem sin_fin (i : Fin n) : 0 < sin (theta n i.val) :=
  sin_pos_of_pos_of_lt_pi (theta_fin i).1 (theta_fin i).2

omit [NeZero n] in
theorem sub_val (i j : Fin n) :
    ((i-j).val:ℝ) = if j ≤ i then (i.val:ℝ)-j.val else i.val - (j.val:ℝ) + n := by
  rw [Fin.val_sub]
  split
  · rename_i h
    rw [show (n-j.val+i.val)%n = i.val-j.val by
      rw [show n-j.val+i.val = i.val-j.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]]
    rw [Nat.cast_sub h]
  · rename_i h
    rw [Nat.mod_eq_of_lt (by omega),Nat.cast_add,Nat.cast_sub (le_of_lt j.isLt)]
    ring

theorem sin_diff (i j : Fin n) : sin (theta n (i.val - (j.val:ℝ))) ≠ 0 := by
  have h := (sin_fin (i-j)).ne'
  rw [sub_val] at h
  split at h
  · exact h
  rwa [theta_add,sin_add_pi,neg_ne_zero] at h

theorem sin_spacing {i j : Fin n} (hne : i ≠ j) :
    sin (((i.val:ℝ)-j.val) * mesh n) ≠ 0 := by
  have he : ((i.val:ℝ)-j.val) * mesh n = theta n i.val - theta n j.val := by
    unfold theta;ring
  have hl {i j : Fin n} (h : j < i) : 0 < sin (theta n i.val - theta n j.val) := by
    apply sin_pos_of_pos_of_lt_pi
    · apply sub_pos.mpr
      apply mul_lt_mul_of_pos_right _ (mesh_pos _)
      exact add_lt_add_left (by exact_mod_cast h : (j.val:ℝ) < i.val) _
    linarith [(theta_fin i).2,(theta_fin j).1]
  rw [he]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [← neg_sub,sin_neg];exact neg_ne_zero.mpr (hl h).ne'
  exact (hl h).ne'

theorem cosec_add (n : ℕ) [NeZero n] (r : ℝ) : cosec n (r+n) = -cosec n r := by
  rw [cosec,cosec,theta_add,sin_add_pi,inv_neg]

theorem slope_add (n : ℕ) [NeZero n] (r : ℝ) : slope n (r+n) = slope n r := by
  rw [slope,slope,theta_add,sin_add_pi,cos_add_pi,neg_div_neg_eq]

theorem cosec_odd (n : ℕ) (r : ℝ) : cosec n (-r-1) = -cosec n r := by
  rw [cosec,cosec,theta_neg,sin_neg,inv_neg]

theorem slope_odd (n : ℕ) (r : ℝ) : slope n (-r-1) = -slope n r := by
  rw [slope,slope,theta_neg,sin_neg,cos_neg,div_neg]

theorem slope_mod (i j : Fin n) :
    slope n (i.val - (j.val:ℝ)) = slope n (i-j).val := by
  rw [sub_val];split
  · rfl
  rw [slope_add]

theorem cosec_mod (i j : Fin n) :
    |cosec n (i.val - (j.val:ℝ))| = |cosec n (i-j).val| := by
  rw [sub_val];split
  · rfl
  rw [cosec_add,abs_neg]

theorem slope_sum (n : ℕ) [NeZero n] : ∑ i : Fin n, slope n i.val = 0 := by
  have he (i : Fin n) : slope n (Fin.rev i).val = -slope n i.val := by
    rw [show ((Fin.rev i).val:ℝ) = -(i.val:ℝ)-1+n by
      rw [Fin.val_rev,Nat.cast_sub (by omega)]
      push_cast;ring, slope_add,slope_odd]
  have hh := Equiv.sum_comp (Fin.revPerm (n:=n)) (fun i => slope n i.val)
  change (∑ i : Fin n, slope n (Fin.rev i).val) = _ at hh
  simp only [he,sum_neg_distrib] at hh
  linarith

theorem slope_row (i : Fin n) : ∑ j : Fin n, slope n (i.val-(j.val:ℝ)) = 0 := by
  simp only [slope_mod]
  exact (Equiv.sum_comp (Equiv.subLeft i) (fun j => slope n j.val)).trans (slope_sum n)

end Cycles.Polar
