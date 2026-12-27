module

public import Cycles.Lowering
public import Cycles.Pressure

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Bare

open Matrix Cycles.Path
variable {L q : ℕ} {I J : Fin q → Site L} {t r : ℝ}

theorem other (t r : ℝ) (h : count I ≠ count J) : reduced t r I J = 0 := by
  rw [reduced,expect]
  apply div_eq_zero_iff.mpr;left
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases hh : heat t (K L r) x y = 0
  · rw [hh,Complex.ofReal_zero,zero_mul]
  rw [show ((annihilate I)ᴴ * annihilate J) y x = 0 from
    by by_contra h';exact h (matrix_support hh h').2,mul_zero]

theorem entry_bd (ht : 0 ≤ t) (r : ℝ) (I J : Fin q → Site L) :
    ‖reduced t r I J‖ ≤ (21:ℝ)^q := by
  rw [reduced,expect,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Z_pos _ _ ht),
    div_le_iff₀ (Z_pos _ _ ht),mul_comm,Z,Matrix.trace,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [sum_eq_single x]
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (heat_pos _ ht r),diag_apply]
    exact mul_le_mul_of_nonneg_left (matrix_bd I J x) (heat_pos _ ht _).le
  · intro y _ hy
    by_cases hh : heat t (K L r) x y = 0
    · rw [hh,Complex.ofReal_zero,zero_mul]
    rw [show ((annihilate I)ᴴ * annihilate J) y x = 0 from
      by by_contra h';exact hy (matrix_support hh h').1,mul_zero]
  simp

theorem block_size (I : Fin q → Site L) :
    #{J : Fin q → Site L | count I = count J} ≤ q.factorial := by
  let p := fun σ : Equiv.Perm (Fin q) => I ∘ σ
  have h : (univ.filter fun J : Fin q → Site L => count I = count J) ⊆ univ.image p := by
    intro J hJ
    have he := (mem_filter.mp hJ).2
    let f := fun z : Site L => Fintype.equivOfCardEq (α:={i // J i = z}) (β:={i // I i = z})
      (congrFun he.symm z)
    obtain ⟨σ,hσ⟩ := (seamEquiv I J).symm f
    exact mem_image.mpr ⟨σ,mem_univ _,(funext hσ).symm⟩
  exact ((card_le_card h).trans card_image_le).trans_eq
    (by simp [Fintype.card_perm])

def weight (I J : Fin q → Site L) : ℝ := if count I = count J then 21^q else 0

theorem row_sum (I : Fin q → Site L) : ∑ J, weight I J ≤ (q.factorial:ℝ) * 21^q := by
  rw [show (∑ J, weight I J) =
      ∑ J : Fin q → Site L with count I = count J, (21:ℝ)^q by rw [sum_filter];rfl,
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (block_size I)) (by positivity)

theorem weight_symm (I J : Fin q → Site L) : weight I J = weight J I := by
  by_cases h : count I = count J
  · simp only [weight, h, ite_true]
  rw [weight,weight,ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem mode_row (u : (Fin q → Site L) → ℂ) (hu : ∑ I, ‖u I‖^2 = 1) :
    (∑ I, ∑ J, ‖u I‖^2 * weight I J) ≤ (q.factorial:ℝ) * 21^q := by
  have h (I : Fin q → Site L) := mul_le_mul_of_nonneg_left (row_sum I) (sq_nonneg ‖u I‖)
  simpa only [Finset.mul_sum,← Finset.sum_mul,hu,one_mul] using
    (sum_le_sum (s:=univ) fun I _ => h I)

theorem mode_term (ht : 0 ≤ t) (r : ℝ) (u : (Fin q → Site L) → ℂ) (I J : Fin q → Site L) :
    ‖star (u I) * reduced t r I J * u J‖ ≤
    (‖u I‖^2 * weight I J + ‖u J‖^2 * weight J I) / 2 := by
  rw [weight_symm J I,weight,norm_mul,norm_mul,norm_star]
  split
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (entry_bd ht r I J) (norm_nonneg _)) (norm_nonneg _)).trans ?_
    linarith only [mul_nonneg (sq_nonneg (‖u I‖-‖u J‖)) (show (0:ℝ) ≤ 21^q by positivity)]
  next he => simp [other t r he]

end Cycles.Bare
