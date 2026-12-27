module

public import Cycles.Square

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n : ℕ} [NeZero n] {U : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}

theorem square_form (hu : U * Uᵀ = 1) (h : (block s U)ᵀ = block s U) (v : Vec (Fin n)) :
    (∑ i, ∑ j, block s U i j * ((lowerOp U i *ᵥ v) ⬝ᵥ (lowerOp U j *ᵥ v))) =
      2*((block s U).trace * (v ⬝ᵥ v) + v ⬝ᵥ free n s *ᵥ v) := by
  have hh := congrArg (fun M => v ⬝ᵥ M *ᵥ v) (square hu h)
  simp only [sum_mulVec,smul_mulVec,add_mulVec,one_mulVec,dotProduct_sum,
    dotProduct_smul,dotProduct_add,smul_eq_mul] at hh
  rw [← hh]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec,move (lowerOp U i)ᵀ,transpose_transpose]

theorem free_vacuum (hu : U * Uᵀ = 1) (h : (block s U)ᵀ = block s U) {P : Mat (Fin n)}
    (hp : ∀ i, modeSign U i * P = -P) :
    free n s * P = (-(block s U).trace) • P := by
  have he := congrArg (fun M => M * P) (square hu h)
  have hz (i : Fin n) : lowerOp U i * P = 0 := by
    rw [lowerOp,sub_mul,annihilation hp,sub_self]
  simp only [Finset.sum_mul,Matrix.smul_mul,mul_assoc,hz,mul_zero,smul_zero,sum_const_zero,
    add_mul,one_mul] at he
  have ht := (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right ht

theorem vacuum_gap (hu : U * Uᵀ = 1) (h : (block s U)ᵀ = block s U)
    {d : ℝ} (hd : 0 ≤ d) (hrow : ∀ i, (∑ j, |block s U i j|) ≤ 2*block s U i i - d) :
    ∃ P : Mat (Fin n), Projector P ∧ P.trace = 1 ∧
    (∀ i, modeSign U i * P = -P) ∧ free n s * P = (-(block s U).trace) • P ∧
    ∀ v, 2*d*(v ⬝ᵥ v - v ⬝ᵥ P *ᵥ v) ≤ (block s U).trace * (v ⬝ᵥ v) +
      v ⬝ᵥ free n s *ᵥ v := by
  obtain ⟨P,hp,ht,hs,hq⟩ := project_vacuum hu
  refine ⟨P,hp,ht,hs,free_vacuum hu h hs,fun v => ?_⟩
  have hc := diagonal_form h hrow (fun i => lowerOp U i *ᵥ v)
  rw [square_form hu h] at hc
  simp only [lower_self hu,← mul_sum] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left (hq v) hd]

def base (n : ℕ) : ℝ := -2 * cosec n 0

theorem vacuum_anti (n : ℕ) [NeZero n] :
    ∃ P : Mat (Fin n), Projector P ∧ P.trace = 1 ∧
    (∀ i, modeSign (anti n) i * P = -P) ∧ free n (-1) * P = base n • P ∧
    ∀ v, 4/(n:ℝ) * (v ⬝ᵥ v - v ⬝ᵥ P *ᵥ v) ≤ v ⬝ᵥ free n (-1) *ᵥ v - base n * (v ⬝ᵥ v) := by
  obtain ⟨P,hp,ht,hs,hv,hq⟩ := vacuum_gap (anti_orthogonal n) (anti_symm n)
    (d:=2/n) (by positivity) cosec_sum
  rw [anti_trace,← neg_mul] at hv
  refine ⟨P,hp,ht,hs,hv,fun v => ?_⟩
  have hz := hq v
  rw [anti_trace] at hz
  rw [base,show (4:ℝ)/n = 2*(2/n) by ring]
  linarith only [hz]

theorem parity_spacing (n : ℕ) [NeZero n] : base n + 1/n ≤ -2 * slope n 0 := by
  have h₀ := (first n).1
  have h₁ := (first n).2
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith)
  have hb : 1/(n:ℝ) ≤ Real.sin (theta n 0) := by
    refine le_trans ?_ (Real.mul_le_sin h₀.le h₁)
    rw [theta,mesh]
    apply le_of_eq
    field_simp
    ring
  refine add_le_of_le_sub_left ?_
  refine hb.trans ?_
  rw [Polar.slope,base,cosec]
  field_simp
  nlinarith only [sq_nonneg (1-Real.cos (theta n 0)),Real.sin_sq_add_cos_sq (theta n 0)]

theorem vacuum_periodic (v : Vec (Fin n)) :
    (base n + 1/n) * (v ⬝ᵥ v) ≤ v ⬝ᵥ free n 1 *ᵥ v := by
  obtain ⟨_,_,_,_,_,hq⟩ := vacuum_gap (periodic_orthogonal n) (per_symm n)
    (d:=0) le_rfl slope_sum_bound
  have h := hq v
  rw [per_trace] at h
  exact (mul_le_mul_of_nonneg_right (parity_spacing n) (sq_nn v)).trans (by linarith)

end Cycles.Spin
