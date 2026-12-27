module

public import Cycles.Series

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank Matrix
variable {L N k : ℕ} {s x y : State L} {t r : ℝ}

theorem row_bound (s : State L) : ∑ t, driver L s t ≤ 3 * shift L := by
  have h (b : Bit L) : (∑ t, if Hop s t b then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_boole]
    have hc : #{t | Hop s t b} ≤ 1 := card_le_one.mpr fun _ h₁ _ h₂ =>
      Hop.unique (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
    exact_mod_cast hc
  simp only [driver,Matrix.of_apply,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm]
  have ht := sum_le_card_nsmul univ _ 1 (fun b _ => h b)
  rw [nsmul_eq_mul,mul_one,card_univ,← shift_card] at ht
  linarith only [ht,(abs_le.mp (zz_bound s.spin)).2]

theorem power_le (k : ℕ) (s u : State L) :
    (driver L ^ k) s u ≤ (3 * shift L)^k := by
  induction k generalizing s with
  | zero => simp only [pow_zero,Matrix.one_apply];split <;> norm_num
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,pow_succ']
    refine le_trans (sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (ih v) (driver_nonneg _ _)) ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row_bound _) (by unfold shift;positivity)

/-- After e³ times the maximal row sum times t, even polynomial moments
have a geometric tail, separately for every initial state. -/
theorem factorial_tail (m k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hk : Real.exp 3 * x ≤ k) :
    (k:ℝ)^m * (x^k / k.factorial) ≤ (m.factorial:ℝ) * Real.exp (-1)^k := by
  have ha := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp
    (Real.pow_div_factorial_le_exp k (Nat.cast_nonneg _) m)
  have hb := (Real.pow_div_factorial_le_exp (Real.exp 3*x) (by positivity) k).trans
    (Real.exp_le_exp.mpr hk)
  rw [mul_pow,← Real.exp_nat_mul,mul_div_assoc] at hb
  have hc := (le_div_iff₀' (Real.exp_pos _)).mpr hb
  refine (mul_le_mul ha hc (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  calc
    _ = m.factorial * (Real.exp (k:ℝ) * Real.exp k / Real.exp (k*3)) := by ring
    _ = _ := by rw [← Real.exp_add,← Real.exp_sub]; congr 2;ring

def boundTime (L : ℕ) (t : ℝ) := Real.exp 3 * (t * (3 * shift L))
def budget (L : ℕ) (t : ℝ) (m : ℕ) :=
  boundTime L t ^ m + m.factorial * (1 - Real.exp (-1))⁻¹

def mass (s : State L) (t r : ℝ) (k : ℕ) := coeff s t r k * (driver L ^ k) s s

theorem mass_pos (s : State L) (ht : 0 ≤ t) (r : ℝ) (k : ℕ) :
    0 ≤ mass s t r k := mul_nonneg (coeff_nonneg _ ht _ _)
  (Kernel.entries_pow_nonneg driver_nonneg _ _ _)

theorem mass_sum (s : State L) (t r : ℝ) : HasSum (mass s t r) (heat t (K L r) s s) :=
  heat_sum s s t r

theorem end_tail (s : State L) (ht : 0 ≤ t) (r : ℝ) (m k : ℕ)
    (hk : boundTime L t ≤ k) :
    (k:ℝ)^m * mass s t r k ≤ heat t (K L r) s s * (m.factorial * Real.exp (-1)^k) := by
  have h₀ : Real.exp (-t*(bare s r + shift L)) ≤ heat t (K L r) s s := by
    have h := (mass_sum s t r).summable.le_tsum 0 (fun j _ => mass_pos _ ht r j)
    rw [(mass_sum s t r).tsum_eq] at h
    simpa only [mass,coeff,pow_zero,Matrix.one_apply_eq,Nat.factorial_zero,Nat.cast_one,
      div_one,mul_one] using h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (power_le k s s)
    (coeff_nonneg _ ht r k)) (pow_nonneg (Nat.cast_nonneg k) m)).trans ?_
  refine le_trans ?_ (mul_le_mul h₀ (factorial_tail m k (x := t*(3*shift L))
    (by unfold shift; positivity) hk) (by unfold shift;positivity) (heat_pos _ ht _).le)
  rw [coeff,mul_pow t]; exact le_of_eq (by ring)

def control (s : State L) (t r : ℝ) (m k : ℕ) :=
  boundTime L t ^ m * mass s t r k +
    heat t (K L r) s s * (m.factorial * Real.exp (-1)^k)

theorem moment_le (s : State L) (ht : 0 ≤ t) (r : ℝ) (m k : ℕ) :
    (k:ℝ)^m * mass s t r k ≤ control s t r m k := by
  have hh := heat_pos s ht r
  by_cases hk : boundTime L t ≤ k
  · exact (end_tail s ht r m k hk).trans (le_add_of_nonneg_left
      (mul_nonneg (pow_nonneg (by unfold boundTime shift;positivity) _) (mass_pos _ ht _ _)))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_not_ge hk) _)
    (mass_pos _ ht r k)).trans (le_add_of_nonneg_right (by positivity))

theorem control_sum (s : State L) (t r : ℝ) (m : ℕ) :
    HasSum (control s t r m) (budget L t m * heat t (K L r) s s) := by
  have h := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [budget,add_mul,mul_comm ((m.factorial:ℝ) * (1 - Real.exp (-1))⁻¹)]
  exact ((mass_sum s t r).mul_left (boundTime L t ^ m)).add
    ((h.mul_left (m.factorial:ℝ)).mul_left (heat t (K L r) s s))

theorem moment (s : State L) (ht : 0 ≤ t) (r : ℝ) (m : ℕ) :
    Summable (fun k : ℕ => (k:ℝ)^m * mass s t r k) ∧
    ∑' k : ℕ, (k:ℝ)^m * mass s t r k ≤ budget L t m * heat t (K L r) s s := by
  have h := control_sum s t r m
  have hs := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg k) m) (mass_pos s ht r k))
    (moment_le s ht r m) h.summable
  exact ⟨hs,(hs.tsum_le_tsum (moment_le s ht r m) h.summable).trans_eq h.tsum_eq⟩

end Cycles.Path
