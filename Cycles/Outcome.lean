module

public import Cycles.Statement

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Rank

scoped instance massMeas : MeasurableSpace Masses := borel Masses
scoped instance massBorel : BorelSpace Masses := ⟨rfl⟩

end Cycles.Rank

namespace Cycles.Path

open Rank MeasureTheory
variable {L : ℕ}

abbrev Layer (L k : ℕ) :=
  Σ s : State L, Perm (number s) × Seats s (number s) × Trail L (number s) k

def History (L : ℕ) := Σ k, Layer L k

instance historyMeas (L : ℕ) : MeasurableSpace (History L) := ⊤

def chance (t r : ℝ) (h : History L) : ℝ :=
  let s := h.2.1
  coeff s t r h.1 * closed ⟨s,h.2.2.2.1⟩ h.2.2.1 h.2.2.2.2 / (number s).factorial / Z L t r

def law (L : ℕ) (t r : ℝ) : Measure (History L) :=
  Measure.sum fun h => ENNReal.ofReal (chance t r h) • Measure.dirac h

def observe (a : Bool) (F : Statistic) (h : History L) : ℝ :=
  F (number h.2.1) h.2.2.1 (travel a ⟨h.2.1,h.2.2.2.1⟩ h.2.2.2.2)

def masses (h : History L) : Masses := fractions (number h.2.1) (profile h.2.2.1)

end Cycles.Path
