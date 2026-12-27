module

public import Cycles.ShiftCost

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

variable {v : Vec (Fin n)}
local notation "P" => parity (Fin n)
local notation "X₀" => ex (0:Fin n)
local notation "S" => shift (1:Fin n)

variable {Q : Matrix (Fin n) (Fin n) ℝ} {levels : Fin n → ℝ} {E : ℝ}
local notation "D" => lowerOp (periodic n)
local notation "B" => block 1 (periodic n)

local notation "T" => fShift n
local notation "R" => fShift n * fShift n
local notation "W" => (fShift n * fShift n - 1)

omit [NeZero n] in
theorem split_cost (x y f : Vec (Fin n)) {w : ℝ} (hw : 0 ≤ w) (he : w ≤ E)
    (hx : x ⬝ᵥ x ≤ (E-w)^2 * (f ⬝ᵥ f)) :
    w * (y ⬝ᵥ y) ≤ w * E * (E-w) * (f ⬝ᵥ f) + E * ((y-x) ⬝ᵥ (y-x)) := by
  rcases he.eq_or_lt with rfl|h
  · have hz : x = 0 := dotProduct_self_eq_zero.mp
      (le_antisymm (by simpa using hx) (sq_nn x))
    rw [hz,sub_zero,sub_self,mul_zero,zero_mul,zero_add]
  have ha := sq_nn (E • x - (E-w) • y)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at ha ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [ha,mul_le_mul_of_nonneg_left hx (mul_nonneg hw (hw.trans he))]

theorem energy_eq_zero (hv : fEnergy n *ᵥ v = E • v) (he : E < 0) : v = 0 := by
  by_contra hh
  have h := f_pos v
  rw [hv,dotProduct_smul,smul_eq_mul] at h
  exact (mul_neg_of_neg_of_pos he (sq_pos hh)).not_ge h

def ShiftBound (n : ℕ) [NeZero n] (E : ℝ) :=
  ∀ v : Vec (Fin n), fEnergy n *ᵥ v = E • v →
    (((fShift n * fShift n - 1) *ᵥ v) ⬝ᵥ ((fShift n * fShift n - 1) *ᵥ v)) ≤ E^2 * (v ⬝ᵥ v)

theorem cost_per_mode (hf : Frame B Q levels) (hv : fEnergy n *ᵥ v = E • v)
    (he : 0 < E) (ih : ∀ e < E, ShiftBound n e) (a : Fin n) :
    2 * (levels a * ((channel Q a *ᵥ (W *ᵥ v)) ⬝ᵥ (channel Q a *ᵥ (W *ᵥ v)))) ≤
      2*E^2*(levels a * ((channel Q a *ᵥ v) ⬝ᵥ (channel Q a *ᵥ v))) -
      4*E*((levels a)^2 * ((channel Q a *ᵥ v) ⬝ᵥ (channel Q a *ᵥ v))) +
      E * ((channel Q a *ᵥ (W *ᵥ v) - W *ᵥ (channel Q a *ᵥ v)) ⬝ᵥ
           (channel Q a *ᵥ (W *ᵥ v) - W *ᵥ (channel Q a *ᵥ v))) := by
  rcases (mode_pos hf a).eq_or_lt with h|h
  · rw [← h,zero_mul,mul_zero,zero_mul,mul_zero,zero_pow (by decide),zero_mul,mul_zero,
      sub_zero,zero_add]
    exact mul_nonneg he.le (sq_nn _)
  rcases le_or_gt (2*levels a) E with h'|h'
  · have ha := ih (E-2*levels a) (by linarith) _ (f_lower_energy hf hv a)
    have hb := split_cost _ (channel Q a *ᵥ (W *ᵥ v)) _ (by positivity) h' ha
    linarith only [hb]
  have ha := energy_eq_zero (f_lower_energy hf hv a) (sub_neg.mpr h')
  have hb := energy_eq_zero (f_lower_energy hf (w_energy hv) a) (sub_neg.mpr h')
  simp [ha,hb]

theorem energy_step (he : 0 < E) (ih : ∀ e < E, ShiftBound n e) : ShiftBound n E := by
  intro v hv
  obtain ⟨Q,l,hf⟩ := RForm.split (per_symm n)
  have hh := sum_le_sum (s:=univ) fun a _ => cost_per_mode hf hv he ih a
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    f_partition hf hv,f_partition hf (w_energy hv)] at hh
  have h := mul_le_mul_of_nonneg_left (shift_cost hf v) he.le
  apply le_of_mul_le_mul_left _ he
  linarith only [hh,h]

end Cycles.Spin
