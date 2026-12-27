module

public import Cycles.Increments

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {r j' : ℕ}

/- Parameter t is inverse frequency. -/
def peak (x : ℝ) := x / (1+x^2)
def kernel (u : Vec (Fin n)) (U : Mat (Fin n)) (d : Vec (Fin n)) (t : ℝ) :=
  quadSum u U d (fun E => peak (t*E))

theorem peak_pos {x : ℝ} (h : 0 ≤ x) : 0 ≤ peak x := by unfold peak;positivity

theorem peak_abs (x : ℝ) : |peak x| ≤ 1 := by
  rw [peak,abs_div,abs_of_pos (show 0 < 1+x^2 by positivity),div_le_one (by positivity)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (1+x)],by nlinarith [sq_nonneg (1-x)]⟩

theorem peak_lower (x b : ℝ) (hx : 0 ≤ x) :
    exp (-x) - exp (-(b*x)) ≤ (b+1) * peak x := by
  have hl : exp (-x) - exp (-(b*x)) ≤ b*x := by
    linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hx),add_one_le_exp (-(b*x))]
  have h₁ : x * exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos x)]
    linarith only [add_one_le_exp x]
  rw [peak,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_left h₁ hx,
    mul_nonneg (sq_nonneg x) (exp_pos (-(b*x))).le]

theorem peak_upper (x : ℝ) (hx : 0 ≤ x) :
    peak x ≤ exp 6 * (exp (-x) - exp (-(2*x))) + 3/4 * peak (x/2) := by
  rcases le_or_gt x 3 with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (peak_pos (by positivity)))
    have hh : peak x ≤ x := by
      rw [peak,div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg hx (sq_nonneg x)]
    have hc : x ≤ exp (6 - 2*x) * (exp x - 1) :=
      (one_mul x).symm.le.trans (mul_le_mul (one_le_exp_iff.mpr (by linarith))
        (by linarith only [add_one_le_exp x]) hx (exp_pos _).le)
    refine hh.trans (hc.trans_eq ?_)
    rw [mul_sub,mul_one,← exp_add,mul_sub,← exp_add,← exp_add]
    ring_nf
  refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))) ?_
  rw [peak,peak,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (show 5 ≤ x^2 by nlinarith) hx]

theorem growth_inc (hu : Ground n u) (hf : Frame (ringH n) U d) (t s : ℝ) :
    growth u s - growth u t =
      quadSum u U d (fun E => exp (-t * E) - exp (-s * E)) := by
  rw [← growth_eq hu hf,← growth_eq hu hf]
  simp only [quadSum,mul_sub,sum_sub_distrib,mul_one]
  ring

theorem growth_mono (hu : Ground n u) : Monotone (growth u) := by
  obtain ⟨U,d,hf⟩ := RForm.split hu.gap.1
  intro t s h
  rw [← sub_nonneg,growth_inc hu hf]
  exact sum_nonneg fun x _ => mul_nonneg (weight_nonneg _ _ _) (sub_nonneg.mpr
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (transition_nonneg hu hf x))))

theorem growth_zero (u : Vec (Fin n)) : growth u 0 = 0 := by simp [growth,defect]

end Cycles.Optic
