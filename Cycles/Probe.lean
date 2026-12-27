module

public import Cycles.Statement

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix
variable {L : ℕ}

abbrev Basis (L : ℕ) := Matrix (State L) (State L) ℝ × (State L → ℝ)

def Valid (r : ℝ) (p : Basis L) :=
  p.1ᵀ*p.1 = 1 ∧ K L r = p.1 * diagonal p.2 * p.1ᵀ

def chosen (L : ℕ) (r : ℝ) : Basis L := Classical.epsilon (Valid r)

def gibbs (L : ℕ) (t r E : ℝ) := Real.exp (-t*E) / Z L t r

def Jentry (p : Basis L) (r : ℝ) (a : Bool) (i j : State L) : ℂ :=
  ∑ y, ∑ x, (p.1 y i:ℂ) * current L r a y x * (p.1 x j:ℂ)

def Pentry (p : Basis L) (a : Bool) (i j : State L) : ℝ :=
  (p.1.col i) ⬝ᵥ (diagonal (pol a) *ᵥ p.1.col j)

/-- Contact minus the real, frequency-even part of the uniform current susceptibility.
The two orientations of a transition are included through the factor two. -/
def kubo (p : Basis L) (t r : ℝ) (a : Bool) (ν : ℝ) :=
  (∑ i, gibbs L t r (p.2 i) * ((p.1.col i) ⬝ᵥ (contact L r a *ᵥ p.1.col i) -
    ((2:ℕ):ℝ) * ∑ j, (p.2 j - p.2 i) * ‖Jentry p r a i j‖^2 / ((p.2 j - p.2 i)^2 + ν^2))) / volume L

/-- Positive-frequency polarization representation with each energy pair counted once. -/
def lehmann (p : Basis L) (t r : ℝ) (a : Bool) (ν : ℝ) :=
  ((2:ℕ):ℝ) / (volume L:ℝ) * ∑ i, ∑ j, if p.2 i < p.2 j then
    (gibbs L t r (p.2 i) - gibbs L t r (p.2 j)) * (p.2 j - p.2 i) *
      Pentry p a i j ^ 2 * (ν^2/((p.2 j - p.2 i)^2 + ν^2)) else 0

def finite (L : ℕ) (t r : ℝ) (a : Bool) (ν : ℝ) := kubo (chosen L r) t r a ν
def F (r : ℝ) (a : Bool) (ν : ℝ) := limUnder atTop (fun L => finite L (beta L) r a ν)
def Drude (r : ℝ) (a : Bool) := limUnder (𝓝[>] (0:ℝ)) (F r a)

end Cycles.Probe
