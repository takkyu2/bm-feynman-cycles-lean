module

public import Cycles.Quad

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

theorem distance_sum (hu : Ground n u) (t : ℝ) (c : Fin n → ℝ)
    (hc : ∀ i j, c i * c (j+i) = c j) :
    (∑ i, ∑ j, c i*c j*correlation u i j t ^ 4) =
      n * ∑ k ∈ range n, c (↑k) * G u k t ^ 4 := by
  have h (i : Fin n) : (∑ j, c i*c j * correlation u i j t ^ 4) =
      ∑ k ∈ range n, c (↑k) * G u k t ^ 4 := by
    rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => c i*c j*correlation u i j t ^ 4),
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    have hh := hu.translated 0 j i t
    rw [zero_add] at hh
    simp only [G,Equiv.coe_addRight,hc,hh,Fin.cast_val_eq_self]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem quad_laplace (hu : Ground n u) (hf : Frame (ringH n) U d) (t : ℝ) :
    quadSum u U d (fun E => exp (-t * E)) = (∑ k ∈ range n, G u k t ^ 4)/2 := by
  have hn := count_pos n
  have h := (quad_gram hf u (fun _ => 1) t).symm.trans
    (distance_sum hu t _ (by simp))
  simp only [one_mul] at h
  simp only [quadSum,weight,div_mul_eq_mul_div,← sum_div,h]
  field_simp

def defect (u : Vec (Fin n)) (t : ℝ) (k : ℕ) := G u k 0 ^ 4 - G u k t ^ 4
def growth (u : Vec (Fin n)) (t : ℝ) := (∑ k ∈ range n, defect u t k) / 2

theorem growth_eq (hu : Ground n u) (hf : Frame (ringH n) U d) (t : ℝ) :
    quadSum u U d (fun E => 1 - exp (-t * E)) = growth u t := by
  have h := quad_laplace hu hf 0
  simp only [neg_zero,zero_mul,exp_zero] at h
  rw [growth]
  simp only [quadSum,mul_sub,sum_sub_distrib,defect] at h ⊢
  rw [h,sub_div]
  exact congrArg (_ - ·) (quad_laplace hu hf t)

def alternating (u : Vec (Fin n)) (t : ℝ) :=
  ∑ k ∈ range n, (-1:ℝ)^k * G u k t ^ 4

theorem alternating_bounds (hu : Ground n u) (hn : n = 4*m) (ht : 0 ≤ t) :
    0 ≤ alternating u t ∧ alternating u t ≤ alternating u 0 := by
  let c (i : Fin n) := (-1:ℝ)^i.val
  have hc (i j : Fin n) : c i * c (j+i) = c j := by
    have hh : (-1:ℝ)^n = 1 := by rw [hn,pow_mul];norm_num
    unfold c;rw [← pow_add,Fin.val_add]
    by_cases h : j.val + i.val < n
    · rw [Nat.mod_eq_of_lt h,show i.val+(j.val+i.val) = j.val+2*i.val by omega,
        pow_add,pow_mul];norm_num
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    calc
      _ = (-1:ℝ)^(i.val+(j.val+i.val-n)) * (-1)^n := by rw [hh,mul_one]
      _ = _ := by
        rw [← pow_add,show i.val+(j.val+i.val-n)+n = j.val+2*i.val by omega,
          pow_add,pow_mul];norm_num
  have hd (s : ℝ) : (∑ i, ∑ j, c i*c j * correlation u i j s ^ 4) = n * alternating u s := by
    rw [distance_sum hu s c hc,alternating]
    congr 1;refine sum_congr rfl fun k hk => ?_
    unfold c;rw [Fin.natCast_eq_mk (mem_range.mp hk)]
  have h := quad_monotone hu c ht
  rw [hd,hd] at h
  exact ⟨nonneg_of_mul_nonneg_right h.1 (count_pos n),le_of_mul_le_mul_left h.2 (count_pos n)⟩

end Cycles.Optic
