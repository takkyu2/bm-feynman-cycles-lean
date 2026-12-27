module

public import Cycles.Selection
public import Cycles.Paths
public import Cycles.Thermal
public import Cycles.WindingLaw
public import Cycles.SpinGap
public import Cycles.Absolute
public import Cycles.SpaceTime
public import Cycles.Decay
public import Cycles.KernelBounds
public import Cycles.Reference
public import Cycles.Coexistence
public import Cycles.SampleLaw
public import Cycles.Matsubara
public import Cycles.Bare
public import Cycles.Filling

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Rank Matrix

theorem uniform_windows (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (∑ π : Perm n, fraction π a) / n.factorial) atTop (𝓝 (1-a)) ∧
    Tendsto (fun n : ℕ => ((∑ π : Perm n, pairMass π a b) / n.factorial) /
      ((n:ℝ)*(n-1:ℝ))) atTop (𝓝 ((max 0 (1-a-b))^2/2)) := by
  simpa only [mean,order_eq] using
    And.intro (mean_fraction_limit ha ha') (mean_pair_limit ha hb)

theorem spin_vacuum (L : ℕ) :
    ∃ u : Word L → ℝ, (∀ x, 0 < u x) ∧ u ⬝ᵥ u = 1 ∧
      spinK L *ᵥ u = spinFloor L • u ∧
      (∀ x b, 1/5 ≤ u (flip x b) / u x ∧ u (flip x b) / u x ≤ 5) ∧
      (∀ v, (1/(period L:ℝ)) * (v ⬝ᵥ v - (u ⬝ᵥ v)^2) ≤
        v ⬝ᵥ spinK L *ᵥ v - spinFloor L * (v ⬝ᵥ v)) := by
  obtain ⟨u,hu,hs,hn,he,hg,hq⟩ := Spin.spin_gap L
  refine ⟨u,hu,hn,he,fun x b => ?_,hq⟩
  rw [Spin.spin_eq] at he
  simpa only [Spin.ratio,Spin.turn_eq,flip] using
    Spin.ratio_bounds (Spin.along_bij L).1 hu he b x

theorem spin_thermal {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Tendsto (fun L => (period L:ℝ)^m * (spinRatio L (a*beta L) - 1)) atTop (𝓝 0) :=
  Spin.spin_decay ha m

end Cycles
