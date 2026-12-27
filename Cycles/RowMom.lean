module

public import Cycles.Convolution

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

variable {A C : Mat (Fin n)} {r b : ℕ} {w : ℝ}

theorem conv_cost {l : ℕ} (h : l ≤ k) (q : ℕ) :
    (k.choose l:ℝ) * (8^l * (l.factorial:ℝ)) *
        ((8*(q:ℝ))^(k-l) * ((k-l).factorial:ℝ)) ≤
      8^l * (8*(q:ℝ))^(k-l) * (k.choose l:ℝ) * k.factorial := by
  have he : (k.choose l:ℝ) * l.factorial * (k-l).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hc : (1:ℝ) ≤ k.choose l := by exact_mod_cast Nat.choose_pos h
  calc
    _ = 8^l * (8*(q:ℝ))^(k-l) * (k.factorial:ℝ) := by rw [← he];ring
    _ ≤ _ := by
      rw [mul_right_comm _ (k.choose l:ℝ)]
      exact le_mul_of_one_le_right (by positivity) hc

theorem moment_bound (hu : Ground n u) (hf : Frame (ringH n) U d)
    (hl : k ≤ b) (hr : b+k < n) (j : Fin n) (q : ℕ) :
    |moment u U d (↑b) j q k| ≤ (8*(q:ℝ))^k * k.factorial := by
  induction q generalizing k with
  | zero =>
    rw [moment_zero,Nat.cast_zero,mul_zero]
    cases k <;> simp
  | succ q ih =>
    rw [moment_succ,Nat.cast_succ,show 8*((q:ℝ)+1) = 8+8*q by ring,add_pow,Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l h => ?_)
    have h' : l ≤ k := Nat.le_of_lt_succ (mem_range.mp h)
    rw [abs_mul,abs_mul,Nat.abs_cast]
    refine le_trans ?_ (conv_cost h' q)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (oneMom_bound hu hf (by omega) (by omega) j)
      (by positivity)) (ih (by omega) (by omega)) (abs_nonneg _) (by positivity)

omit [NeZero n] in
theorem quad_moment (u : Vec (Fin n)) (U : Mat (Fin n)) (d : Vec (Fin n)) (k : ℕ) :
    quadSum u U d (fun E => E^k) =
      (∑ i, ∑ j, moment u U d i j 4 k) / (2*n) := by
  have h (x : Quad n) : strength u U (fun _ => 1) x =
      ∑ i, ∑ j, amplitude u U i x * amplitude u U j x := by
    simp only [strength,sq,one_mul,Finset.sum_mul_sum]
  simp only [quadSum,weight,div_mul_eq_mul_div,← sum_div,h,Finset.sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm];rfl

theorem row_moment (hu : Ground n u) (hf : Frame (ringH n) U d) (b : Fin n) (k : ℕ) :
    quadSum u U d (fun E => E^k) = (∑ j, moment u U d b j 4 k)/2 := by
  have hh (i : Fin n) : (∑ j, moment u U d i j 4 k) = ∑ j, moment u U d b j 4 k := by
    refine sum_equiv (Equiv.addRight (b-i)) (by simp) fun j _ => ?_
    simpa only [Equiv.coe_addRight,add_sub_cancel] using
      (moment_shift hu hf i j (b-i) 4 k).symm
  rw [quad_moment]
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have := count_pos n
  field_simp

theorem near_moment (hu : Ground n u) (hf : Frame (ringH n) U d) (ho : Odd k)
    (hn : 2*k+1 < n) :
    quadSum u U d (fun E => E^k) =
      (∑ j ∈ range (2*k+2), moment u U d (↑(k+1:ℕ)) (↑j) 4 k)/2 := by
  rw [row_moment hu hf (↑(k+1:ℕ))]
  congr 1
  rw [show (∑ j, moment u U d (↑(k+1:ℕ)) j 4 k) =
      ∑ j ∈ range n, moment u U d (↑(k+1:ℕ)) (↑j) 4 k by rw [← Fin.sum_univ_eq_sum_range];simp]
  symm;refine sum_subset (range_mono (by omega)) ?_
  intro j hj hj'
  rw [mem_range] at hj
  rw [mem_range] at hj'
  apply moment_outside hu hf (by omega) (by omega) ho
  unfold Outside;rw [Fin.natCast_eq_mk hj];simp;omega

end Cycles.Optic
