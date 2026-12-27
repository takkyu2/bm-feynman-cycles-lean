module

public import Cycles.Fibers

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

theorem dispersion (E : ℝ) : ShiftBound n E := by
  obtain ⟨U,d,hf⟩ := RForm.split (f_symm n)
  let bad := (univ.image d).filter fun e => ¬ShiftBound n e
  have mem {e : ℝ} (h : ¬ShiftBound n e) : e ∈ bad := by
    refine mem_filter.mpr ⟨?_,h⟩
    unfold ShiftBound at h
    push Not at h
    obtain ⟨w,hw,hl⟩ := h
    apply hf.found (f_symm n) hw
    intro hz;rw [hz,mulVec_zero,zero_dotProduct,mul_zero] at hl
    exact (lt_irrefl _ hl)
  by_contra h
  obtain ⟨e,he,hmin⟩ := exists_min_image bad id ⟨E,mem h⟩
  apply (mem_filter.mp he).2
  rcases lt_trichotomy e 0 with hn|hn|hn
  · intro v hv
    rw [energy_eq_zero hv hn,mulVec_zero,zero_dotProduct,mul_zero]
  · subst e;intro v hv
    rw [null_energy hv,zero_dotProduct,zero_pow (by decide),zero_mul]
  apply energy_step hn
  intro x hx
  by_contra hh
  exact hx.not_ge (hmin x (mem hh))

theorem shift_vs_energy (v : Vec (Fin n)) :
    (W *ᵥ v) ⬝ᵥ (W *ᵥ v) ≤ (fEnergy n *ᵥ v) ⬝ᵥ (fEnergy n *ᵥ v) :=
  extend_bound (f_symm n) w_energy (fun {_ e} hv => dispersion e _ hv) v

theorem translate_odd (hv : P *ᵥ v = -v) :
    W *ᵥ v = shift 2 *ᵥ v - v := by
  have h : P *ᵥ (S *ᵥ v) = -(S *ᵥ v) := by
    rw [mulVec_mulVec,← shift_parity,← mulVec_mulVec,hv,mulVec_neg]
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,f_odd hv,f_odd h,mulVec_mulVec,← shift_add,
    one_add_one_eq_two]

theorem odd_bound (hv : P *ᵥ v = -v) :
    (shift 2 *ᵥ v - v) ⬝ᵥ (shift 2 *ᵥ v - v) ≤
      RForm.shifted (ringH n) (base n) v ⬝ᵥ RForm.shifted (ringH n) (base n) v := by
  let a := -base n - (B).trace
  have ha : 0 ≤ a := by
    unfold a
    rw [per_trace]
    linarith only [parity_spacing n,show (0:ℝ) ≤ 1/n from by positivity]
  have he : RForm.shifted (ringH n) (base n) v = fEnergy n *ᵥ v + a • v := by
    unfold RForm.shifted fEnergy a
    rw [add_mulVec,smul_mulVec,one_mulVec,odd_free v hv]
    module
  rw [← translate_odd hv,he]
  refine le_trans (shift_vs_energy v) ?_
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (fEnergy n *ᵥ v) v]
  linarith only [mul_nonneg ha (f_pos v),mul_nonneg ha (mul_nonneg ha (sq_nn v))]

end Cycles.Spin
