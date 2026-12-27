module

public import Cycles.Growth

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {r j' : ℕ}

theorem lead_many {p : ℕ} (hn : n = 4*m) (hr : 1 ≤ r) (hm : 2^p*r ≤ m) :
    (p:ℝ)*(exp (-133)/2) ≤ lead n (2^p*r) - lead n r := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',mul_assoc] at hm ⊢
    have h : 0 < 2^p*r := Nat.mul_pos (by positivity) hr
    rw [Nat.cast_succ]
    linarith only [(lead_step hn h hm).1,ih (by omega)]

theorem threshold (ht : 1 ≤ t) :
    ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ t ∧ t ≤ 2*r := by
  have hl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num;exact ht)
  refine ⟨_,hl,Nat.floor_le (by linarith),?_⟩
  linarith only [Nat.lt_floor_add_one t,show (1:ℝ) ≤ ⌊t⌋₊ from by exact_mod_cast hl]

def incBound := 2 * exp 1 + 2 * errBound

theorem inc_pos : 0 < incBound := by
  unfold incBound errBound decayConstant
  positivity

theorem growth_upper (hu : Ground n u) (hn : n = 4*m) (ht : 1 ≤ t) (hm : 2*t ≤ m) :
    growth u (2*t) - growth u t ≤ incBound := by
  obtain ⟨r,hr,h₁,h₂⟩ := threshold ht
  have hk : 2*r ≤ m := by exact_mod_cast (show 2*(r:ℝ) ≤ m by linarith)
  have he := (approximation hu hn (by omega : 1 ≤ 2*r) hk
    (by push_cast;linarith : (↑(2*r:ℕ):ℝ) ≤ 2*t) (by push_cast;linarith)).2
  unfold incBound
  linarith only [he,(approximation hu hn hr (by omega) h₁ h₂).1,(lead_step hn hr hk).2]

theorem growth_lower {p : ℕ} (hu : Ground n u) (hn : n = 4*m) (ht : 1 ≤ t)
    (hm : (2:ℝ)^p*t ≤ m) :
    p*(exp (-133)/2) - 2*errBound ≤ growth u ((2:ℝ)^p*t) - growth u t := by
  obtain ⟨r,hr,h₁,h₂⟩ := threshold ht
  have hp : 0 < (2:ℝ)^p := by positivity
  have hk : 2^p*r ≤ m := by
    exact_mod_cast (mul_le_mul_of_nonneg_left h₁ hp.le).trans hm
  have h₀ : 1 ≤ 2^p*r := Nat.mul_pos (by positivity) hr
  have h₃ : r ≤ m := le_trans (Nat.le_mul_of_pos_left r (by positivity)) hk
  have he := (approximation hu hn h₀ hk
    (by push_cast;gcongr : (↑(2^p*r:ℕ):ℝ) ≤ (2:ℝ)^p*t)
    (by push_cast;linarith only [mul_le_mul_of_nonneg_left h₂ hp.le])).1
  linarith only [he,(approximation hu hn hr h₃ h₁ h₂).2,lead_many hn hr hk]

theorem factor_exists : ∃ b : ℝ, 1 ≤ b ∧
    ∀ {n m : ℕ} [NeZero n] {u : Vec (Fin n)} {t : ℝ}, Ground n u → n = 4*m →
      1 ≤ t → b*t ≤ m → 1 ≤ growth u (b*t) - growth u t := by
  obtain ⟨p,hp⟩ := exists_nat_gt ((1+2*errBound)/(exp (-133)/2))
  rw [div_lt_iff₀ (by positivity)] at hp
  refine ⟨2^p,one_le_pow₀ (by norm_num),?_⟩
  intro n m _ u t hu hn ht hm
  exact le_trans (by linarith only [hp]) (growth_lower hu hn ht hm)

end Cycles.Optic
