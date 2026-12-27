module

public import Cycles.Laplace

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

def reference (L : ℕ) (ν : ℝ) :=
  kernel (vacuum L) (modes L) (values L) ν⁻¹

def response (ν : ℝ) := limUnder atTop (fun L => reference L ν)

theorem reference_limit {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun L => reference L ν) atTop (𝓝 (response ν)) := by
  apply tendsto_nhds_limUnder
  exact fixed_kernel hν

theorem window : ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
    c ≤ response ν ∧ response ν ≤ upper := by
  obtain ⟨b,c,_,hc,h⟩ := positive_window
  refine ⟨c,hc,fun ν hν hν' => ?_⟩
  have ht : Tendsto (fun k : ℕ => 4*k+3) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk;omega
  have hz := (reference_limit hν).comp ht
  apply isClosed_Icc.mem_of_tendsto hz
  obtain ⟨N,hN⟩ := exists_nat_gt (b*ν⁻¹)
  filter_upwards [eventually_ge_atTop N] with k hk
  change reference (4*k+3) ν ∈ Set.Icc c upper
  exact h (ground (4*k+3)) (frame (4*k+3)) (m:=k+2) (by omega)
    ((one_le_inv₀ hν).mpr hν')
    (hN.le.trans (by exact_mod_cast (show N ≤ k+2 by omega)))

end Cycles.Optic
