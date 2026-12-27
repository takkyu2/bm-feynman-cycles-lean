module

public import Cycles.Fold

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {r j' : ℕ}

theorem inverse_cube (x : ℝ) (hx : 1 ≤ x) :
    1/(2*x+1)^3 ≤ 1/x^2 - 1/(x+1)^2 := by
  have hh : 0 < x := by linarith
  field_simp
  linarith only [show 0 ≤ x^4 from by positivity,show 0 ≤ x^3 from by positivity,
    sq_nonneg x,hh]

theorem tail_cube (hr : 1 ≤ r) (hm : r ≤ m) :
    (∑ j ∈ range (m-r), 1 / (↑(2*(r+j)+1:ℕ):ℝ)^3) ≤ 1 / (r:ℝ)^2 := by
  have h (j : ℕ) : 1 / (↑(2*(r+j)+1:ℕ):ℝ)^3 ≤
      1 / (↑(r+j:ℕ):ℝ)^2 - 1 / (↑(r+(j+1):ℕ):ℝ)^2 := by
    rw [← Nat.add_assoc,Nat.cast_succ,Nat.cast_succ,Nat.cast_mul,Nat.cast_ofNat]
    exact inverse_cube _ (by exact_mod_cast (show 1 ≤ r+j by omega))
  refine (sum_le_sum fun j _ => h j).trans ?_
  have ha := sum_range_sub (fun k => 1 / (↑(r+k:ℕ):ℝ)^2) (m-r)
  rw [sum_sub_distrib,add_zero,Nat.add_sub_of_le hm] at ha
  rw [sum_sub_distrib]
  linarith only [ha,show (0:ℝ) ≤ 1/(m:ℝ)^2 from by positivity]

def lead (n r : ℕ) := 2 * ∑ j ∈ range r, spatial n (2*j+1)^4
def errBound := 2*decayConstant + 512 * exp 1 + 1

theorem short_sum (hu : Ground n u) (hn : n = 4*m) (hr : 1 ≤ r) (hm : r ≤ m)
    (h₁ : (r:ℝ) ≤ t) (h₂ : t ≤ 2*r) :
    lead n r - 2*decayConstant ≤ 2 * (∑ j ∈ range r, defect u t (2*j+1)) ∧
      2 * (∑ j ∈ range r, defect u t (2*j+1)) ≤ lead n r := by
  have he : (∑ j ∈ range r, defect u t (2*j+1)) =
      (∑ j ∈ range r, spatial n (2*j+1)^4) - (∑ j ∈ range r, G u (2*j+1) t ^ 4) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [defect,hu.initial (by omega)]
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have ht := hp.trans_le h₁
  have hmax : t ≤ n := h₂.trans (by exact_mod_cast (show 2*r ≤ n by omega))
  have hh := sum_le_sum (s:=range r) fun j _ => hu.time_four
    (r:=2*m-1) (by omega) (by omega) (2*j+1) ht hmax
  have hz : 0 ≤ ∑ j ∈ range r, G u (2*j+1) t ^ 4 := sum_nonneg fun _ _ => by positivity
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  have hu' : r * (decayConstant / t) ≤ decayConstant := by
    rw [← mul_div_assoc,div_le_iff₀ ht,mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ ((by norm_num : (0:ℝ) ≤ 4096).trans decay_one)
  rw [he,lead]
  constructor <;> linarith only [hh,hz,hu']

end Cycles.Optic
