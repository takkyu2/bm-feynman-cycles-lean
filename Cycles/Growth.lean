module

public import Cycles.Annulus

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {r j' : ℕ}

theorem long_sum (hu : Ground n u) (hn : n = 4*m) (hr : 1 ≤ r) (hm : r ≤ m)
    (ht : 0 ≤ t) (h₂ : t ≤ 2*r) :
    0 ≤ (∑ j ∈ range (m-r), defect u t (2*(r+j)+1)) ∧
      2 * (∑ j ∈ range (m-r), defect u t (2*(r+j)+1)) ≤ 512 * exp 1 := by
  have h (j : ℕ) (hj : j ∈ range (m-r)) :
      0 ≤ defect u t (2*(r+j)+1) ∧ defect u t (2*(r+j)+1) ≤
        64 * exp 1 * t^2 * (1 / (↑(2*(r+j)+1:ℕ):ℝ)^3) := by
    have := mem_range.mp hj
    rw [defect,hu.initial (by omega),← mul_div_assoc,mul_one]
    exact hu.space_time (m:=2*m-1) (by omega) (by omega) ⟨r+j,rfl⟩ (by omega) ht
  refine ⟨sum_nonneg fun j hj => (h j hj).1,?_⟩
  have hh := sum_le_sum fun j hj => (h j hj).2
  rw [← Finset.mul_sum] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left (tail_cube hr hm) (by positivity))
  have ha : t^2 * (1 / (r:ℝ)^2) ≤ 4 := by
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ ht h₂ 2]
  linarith only [he,mul_le_mul_of_nonneg_left ha (exp_pos 1).le]

theorem approximation (hu : Ground n u) (hn : n = 4*m) (hr : 1 ≤ r) (hm : r ≤ m)
    (h₁ : (r:ℝ) ≤ t) (h₂ : t ≤ 2*r) :
    lead n r - errBound ≤ growth u t ∧ growth u t ≤ lead n r + errBound := by
  have ht := (Nat.cast_nonneg r).trans h₁
  have ha := alternate_remainder hu (by omega : 0 < m) hn ht
  have hb := long_sum hu hn hr hm ht h₂
  have hc := short_sum hu hn hr hm h₁ h₂
  have hh : oddPart u t m = 2 * ((∑ j ∈ range r, defect u t (2*j+1)) +
      ∑ j ∈ range (m-r), defect u t (2*(r+j)+1)) := by
    rw [oddPart,← sum_range_add (fun j => defect u t (2*j+1)),Nat.add_sub_of_le hm]
  rw [hh] at ha
  unfold errBound
  constructor <;> linarith only [ha,hb,hc,decay_one,exp_pos 1]

theorem lead_step (hn : n = 4*m) (hr : 1 ≤ r) (hm : 2*r ≤ m) :
    exp (-133) / 2 ≤ lead n (2*r) - lead n r ∧ lead n (2*r) - lead n r ≤ 2 * exp 1 := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have h (j : ℕ) (hj : j ∈ range r) :
      exp (-133) / (4*r) ≤ spatial n (2*(r+j)+1)^4 ∧
      spatial n (2*(r+j)+1)^4 ≤ exp 1 / r := by
    have := mem_range.mp hj
    obtain ⟨ha,hb⟩ := spatial_four (m:=2*m-1) (by omega) (by omega : n = _)
      (by omega : 2*(r+j)+1 ≤ 2*m-1+1)
    refine ⟨le_trans ?_ ha,hb.trans ?_⟩
    · exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
        (by exact_mod_cast (show 2*(r+j)+1+1 ≤ 4*r by omega))
    exact div_le_div_of_nonneg_left (exp_pos _).le hp
      (by exact_mod_cast (show r ≤ 2*(r+j)+1+1 by omega))
  have hl := sum_le_sum fun j hj => (h j hj).1
  have hu := sum_le_sum fun j hj => (h j hj).2
  rw [sum_const,card_range,nsmul_eq_mul,show (r:ℝ) * (exp (-133)/(4*r)) = exp (-133)/4 by
    field_simp] at hl
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne'] at hu
  simp only [lead,two_mul r,sum_range_add]
  constructor <;> linarith only [hl,hu]

end Cycles.Optic
