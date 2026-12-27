module

public import Cycles.Angle

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Polar

open Real Matrix
variable {n : ℕ} [NeZero n]

def anti (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => cosec n (i.val - (j.val:ℝ)) / n

def periodic (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (1 + slope n (i.val - (j.val:ℝ))) / n

theorem slope_col (j : Fin n) : ∑ i : Fin n, slope n (i.val-(j.val:ℝ)) = 0 := by
  simp only [slope_mod]
  exact (Equiv.sum_comp (Equiv.subRight j) (fun i => slope n i.val)).trans (slope_sum n)

theorem periodic_row (i : Fin n) : ∑ j, periodic n i j = 1 := by
  simp only [periodic,Matrix.of_apply,← sum_div,sum_add_distrib,slope_row,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,div_self (count_pos n).ne']

theorem periodic_col (j : Fin n) : ∑ i, periodic n i j = 1 := by
  simp only [periodic,Matrix.of_apply,← sum_div,sum_add_distrib,slope_col,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,div_self (count_pos n).ne']

theorem cosec_prod {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    cosec n (i.val - (k.val:ℝ)) * cosec n (j.val - (k.val:ℝ)) =
      (slope n (j.val - (k.val:ℝ)) - slope n (i.val - (k.val:ℝ))) /
        sin (((i.val:ℝ)-j.val) * mesh n) := by
  apply (eq_div_iff (sin_spacing h)).mpr
  rw [show ((i.val:ℝ)-j.val)*mesh n = theta n (i.val - (k.val:ℝ)) -
    theta n (j.val - (k.val:ℝ)) by unfold theta;ring,sin_sub]
  unfold cosec slope
  have h₁ := sin_diff i k
  have h₂ := sin_diff j k
  field_simp

theorem slope_prod (i j k : Fin n) :
    1 + slope n (i.val-(k.val:ℝ)) * slope n (j.val-(k.val:ℝ)) =
      cos (((i.val:ℝ)-j.val) * mesh n) *
        (cosec n (i.val-(k.val:ℝ)) * cosec n (j.val-(k.val:ℝ))) := by
  rw [show ((i.val:ℝ)-j.val)*mesh n = theta n (i.val - (k.val:ℝ)) -
    theta n (j.val - (k.val:ℝ)) by unfold theta;ring,cos_sub]
  unfold cosec slope
  have h₁ := sin_diff i k
  have h₂ := sin_diff j k
  field_simp
  ring

theorem anti_off {i j : Fin n} (h : i ≠ j) :
    (anti n * (anti n)ᵀ) i j = 0 := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,anti,Matrix.of_apply,
    div_mul_div_comm,cosec_prod h,← sum_div,sum_sub_distrib,slope_row,sub_zero,zero_div]

theorem relation (i j : Fin n) :
    (periodic n * (periodic n)ᵀ) i j =
      cos (((i.val:ℝ)-j.val)*mesh n) * (anti n * (anti n)ᵀ) i j := by
  have he (x y : ℝ) : (1+x)*(1+y) = x+y+(1+x*y) := by ring
  simp only [Matrix.mul_apply,Matrix.transpose_apply,periodic,anti,Matrix.of_apply,
    div_mul_div_comm,he,slope_prod,← sum_div,sum_add_distrib,slope_row,zero_add,← mul_sum]
  rw [mul_div_assoc]

/-- Off-diagonals vanish by a cotangent difference. Row and column sums
of the periodic transform give both normalizations, including the zero mode. -/
theorem periodic_orthogonal (n : ℕ) [NeZero n] :
    periodic n * (periodic n)ᵀ = 1 := by
  have ho {i j : Fin n} (h : i ≠ j) : (periodic n * (periodic n)ᵀ) i j = 0 := by
    rw [relation,anti_off h,mul_zero]
  ext i j
  by_cases he : i = j
  · subst j
    have hu : ∑ j, (periodic n * (periodic n)ᵀ) i j = 1 := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      rw [sum_comm]
      simp only [← mul_sum,periodic_col,mul_one,periodic_row]
    rwa [sum_eq_single i (fun j _ hj => ho hj.symm) (by simp),← Matrix.one_apply_eq (n:=Fin n) (α:=ℝ) i] at hu
  rw [ho he,Matrix.one_apply_ne he]

theorem anti_orthogonal (n : ℕ) [NeZero n] : anti n * (anti n)ᵀ = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    have h := relation i i
    rw [periodic_orthogonal,sub_self,zero_mul,cos_zero,one_mul] at h
    exact h.symm
  rw [anti_off he,Matrix.one_apply_ne he]

end Cycles.Polar
