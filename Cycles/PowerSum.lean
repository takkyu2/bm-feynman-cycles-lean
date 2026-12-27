module

public import Cycles.RowMom

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

def sample (L : ℕ) (f : ℝ → ℝ) := quadSum (vacuum L) (modes L) (values L) f
def powerSum (L k : ℕ) := sample L (fun E => E^k)

theorem power_sum_limit (ho : Odd k) : HasLimit (fun L => powerSum L k) := by
  have hh := HasLimit.finite (s:=range (2*k+2)) (F:=fun L j =>
    moment (vacuum L) (modes L) (values L) (↑(k+1:ℕ)) (↑j) 4 k)
    (fun j _ => moment_limit (by omega) j 4)
  refine (hh.mul (HasLimit.const (2:ℝ)⁻¹)).transfer ?_
  filter_upwards [eventually_ge_atTop (2*k)] with L hL
  rw [powerSum,sample,near_moment (ground L) (frame L) ho (by omega),div_eq_mul_inv]

theorem power_sum_nonneg (L k : ℕ) : 0 ≤ powerSum L k :=
  sum_nonneg fun x _ => mul_nonneg (weight_nonneg _ _ _)
    (pow_nonneg (transition_nonneg (ground L) (frame L) x) _)

theorem power_sum_bound (ho : Odd k) (hn : 2*k+1 < L+5) :
    powerSum L k ≤ ((k:ℝ)+1) * 32^k * k.factorial := by
  have hx (j : ℕ) (_ : j ∈ range (2*k+2)) :
      moment (vacuum L) (modes L) (values L) (↑(k+1:ℕ)) (↑j) 4 k ≤
        (32:ℝ)^k * k.factorial := by
    refine (le_abs_self _).trans ?_
    simpa only [Nat.cast_ofNat,show (8:ℝ)*4 = 32 by norm_num] using moment_bound (ground L) (frame L) (by omega : k ≤ k+1)
      (by omega) (↑j) 4
  rw [powerSum,sample,near_moment (ground L) (frame L) ho hn]
  have h := sum_le_sum hx
  rw [sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h ⊢
  linarith only [h]

theorem power_sum_compare {l : ℕ} (hk : 1 ≤ k) (h : k ≤ l) (L : ℕ) :
    powerSum L k ≤ powerSum L 1 + powerSum L l := by
  simp only [powerSum,sample,quadSum,← sum_add_distrib,← mul_add,pow_one]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _ _)
  have ha := transition_nonneg (ground L) (frame L) x
  rcases le_total (transition (values L) x) 1 with h'|h'
  · refine le_add_of_le_of_nonneg ?_ (pow_nonneg ha _)
    simpa only [pow_one] using pow_le_pow_of_le_one ha h' (show 1 ≤ k by omega)
  exact le_add_of_nonneg_of_le ha (pow_le_pow_right₀ h' h)

end Cycles.Optic
