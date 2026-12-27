module

public import Cycles.Factorial

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

def jet (k L : ℕ) (t : ℝ) :=
  sample L (fun E => E^(k+1) * cos (t*E+k*π/2))

theorem jet_deriv (k L : ℕ) (t : ℝ) :
    HasDerivAt (jet k L) (jet (k+1) L t) t := by
  unfold jet sample quadSum
  refine HasDerivAt.fun_sum fun x _ => ?_
  let E := transition (values L) x
  let c := weight (vacuum L) (modes L) x
  have h := (((((hasDerivAt_id' t).mul_const E).add_const (k*π/2)).cos).const_mul
    (E^(k+1))).const_mul c
  convert h using 1
  change c * (E^(k+1+1) * cos (t*E+↑(k+1:ℕ)*π/2)) = _
  rw [Nat.cast_succ,show t*E+((k:ℝ)+1)*π/2 = (t*E+k*π/2)+π/2 by ring,cos_add_pi_div_two,
    pow_succ _ (k+1)]
  ring

theorem jet_zero (k : ℕ) : HasLimit (fun L => jet k L 0) := by
  have h (L : ℕ) : jet k L 0 = powerSum L (k+1) * cos (k*π/2) := by
    simp only [jet,sample,quadSum,powerSum,zero_mul,zero_add,Finset.sum_mul,mul_assoc]
  simp only [h]
  rcases Nat.even_or_odd k with he|ho
  · exact (power_sum_limit he.add_one).mul (HasLimit.const _)
  obtain ⟨j,hj⟩ := ho
  have hz : cos (k*π/2) = 0 := by
    rw [hj,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,
      show (2*(j:ℝ)+1)*π/2 = π/2 + j*π by ring,cos_add_nat_mul_pi,cos_pi_div_two,mul_zero]
  simp only [hz,mul_zero];exact HasLimit.const _

theorem jet_bound (k L : ℕ) (t : ℝ) : |jet k L t| ≤ powerSum L (k+1) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have hw := weight_nonneg (vacuum L) (modes L) x
  have ht := transition_nonneg (ground L) (frame L) x
  rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg hw (pow_nonneg ht (k+1)))]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem jet_uniform (k : ℕ) :
    ∀ᶠ L in atTop, ∀ t, |jet k L t| ≤ 65536 * 256^k * k.factorial := by
  filter_upwards [eventually_ge_atTop (2*(k+2))] with L h t
  exact (jet_bound _ _ _).trans (power_bound (by omega))

end Cycles.Optic
