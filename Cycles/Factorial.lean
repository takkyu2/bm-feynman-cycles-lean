module

public import Cycles.PowerSum

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

theorem short_fact (k : ℕ) :
    ((k+2).factorial:ℝ) ≤ 2^(k+2) * 2 * (k.factorial:ℝ) := by
  have h : (k+2).choose 2 * 2 * k.factorial = (k+2).factorial := by
    simpa [Nat.factorial] using Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ k+2)
  exact_mod_cast (show (k+2).factorial ≤ 2^(k+2)*2*k.factorial by
    rw [← h];gcongr;exact Nat.choose_le_two_pow _ _)

theorem tame {l : ℕ} (h : l ≤ k+2) (ho : Odd l) (hn : 2*(k+2)+1 < L+5) :
    powerSum L l ≤ 32768 * 256^k * k.factorial := by
  have h₁ : (l:ℝ)+1 ≤ 2^l := by exact_mod_cast (Nat.lt_two_pow_self (n:=l))
  have h₂ : (l.factorial:ℝ) ≤ (k+2).factorial := by exact_mod_cast Nat.factorial_le h
  refine (power_sum_bound ho (by omega : 2*l+1 < L+5)).trans ?_
  calc
    _ ≤ (2:ℝ)^l * 32^l * (2^(k+2)*2*k.factorial) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) (h₂.trans (short_fact k))
        (by positivity) (by positivity)
    _ ≤ (2:ℝ)^(k+2) * 32^(k+2) * (2^(k+2)*2*k.factorial) := by gcongr <;> norm_num
    _ ≤ _ := by
      rw [pow_add,pow_add,show (256:ℝ) = 2*32*2*2 by norm_num]
      have hh : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have he := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2^k * 32^k * 2^k * k.factorial by positivity)
      simp only [mul_pow];linarith only [he]

theorem power_bound (hn : 2*(k+2)+1 < L+5) :
    powerSum L (k+1) ≤ 65536 * 256^k * k.factorial := by
  obtain ⟨l,h₁,h₂,ho⟩ : ∃ l, k+1 ≤ l ∧ l ≤ k+2 ∧ Odd l := by
    rcases Nat.even_or_odd (k+1) with h|h
    · exact ⟨_,Nat.le_succ _,le_rfl,h.add_one⟩
    exact ⟨_,le_rfl,Nat.le_succ _,h⟩
  linarith only [power_sum_compare (by omega) h₁ L,tame h₂ ho hn,
    tame (by omega : 1 ≤ k+2) (by decide) hn]

theorem mass_bound (L : ℕ) : powerSum L 1 ≤ 64 := by
  have h := power_sum_bound (k:=1) (by decide) (by omega : 2*1+1<L+5)
  norm_num at h;exact h

end Cycles.Optic
