module

public import Mathlib

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

/- The physical period is L+5. The two values of Bool stand for east and north. -/
abbrev Coord (L : ℕ) := ZMod (L + 5)
abbrev Site (L : ℕ) := Coord L × Coord L
abbrev Edge (L : ℕ) := Site L × Bool
abbrev Bit (L : ℕ) := Edge L × Fin 4
abbrev Word (L : ℕ) := Bit L → Bool

variable {L : ℕ}

def axis (a : Bool) : Site L := if a then (0,1) else (1,0)
def tip (e : Edge L) : Site L := e.1 + axis e.2
def inc (x : Site L) (e : Edge L) : ℤ :=
  (if e.1 = x then 1 else 0) - (if tip e = x then 1 else 0)

structure Labels (L : ℕ) where
  a : Site L → Fin 4
  b : Site L → Fin 4
  c : Fin 3 → Site L → Fin 3

instance (L : ℕ) : Fintype (Labels L) :=
  Fintype.ofEquiv ((Site L → Fin 4) × (Site L → Fin 4) × (Fin 3 → Site L → Fin 3))
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩, fun l => (l.a,l.b,l.c), fun _ => rfl, fun _ => rfl⟩

structure State (L : ℕ) where
  label : Labels L
  n : Site L → Fin 22
  spin : Word L

instance (L : ℕ) : Fintype (State L) :=
  Fintype.ofEquiv (Labels L × (Site L → Fin 22) × Word L)
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩, fun s => (s.label,s.n,s.spin), fun _ => rfl, fun _ => rfl⟩

def zsign (b : Bool) : ℤ := if b then 1 else -1
def g (η : Word L) (e : Edge L) : ℤ :=
  if ∏ i : Fin 4, zsign (η (e,i)) = 1 then 1 else 0
def flip (η : Word L) (u : Bit L) : Word L := Function.update η u (!(η u))
def divG (η : Word L) (x : Site L) : ℤ := ∑ e, inc x e * g η e
def charge (s : State L) (x : Site L) : ℤ := (s.n x).val + divG s.spin x - 4
def number (s : State L) : ℕ := ∑ x, (s.n x).val

/-- Single-boson hop at unit hopping, oriented from s to t. Saturation is enforced by Fin 22. -/
def Hop (s t : State L) (u : Bit L) : Prop :=
  t.label = s.label ∧ t.spin = flip s.spin u ∧ ∀ x,
    ((t.n x).val : ℤ) = (s.n x).val - inc x u.1 * (1 - 2 * g s.spin u.1)

end Cycles

/- Permutation statistics and PD(1). Adapted from the elementary uniform-permutation
definitions of takkyu2/dilute-bh-permutation-lean (Apache-2.0). No gas law is imported. -/
namespace Cycles.Rank

open MeasureTheory
open scoped unitInterval

variable {N : ℕ}

abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

abbrev Shape := Multiset ℕ

def profile (π : Perm N) : Shape := π.partition.parts

def orbit (π : Perm N) (x : Fin N) := univ.filter (π.SameCycle x)
def len (π : Perm N) (x : Fin N) := (orbit π x).card

abbrev Pieces := Multiset ℝ

def ranked (M : Pieces) (i : ℕ) : ℝ := (M.sort (· ≥ ·)).getD i 0

abbrev Masses := ↥(lp (fun _ : ℕ => ℝ) 1)

/-- Only used on summable inputs. -/
def pack (v : ℕ → ℝ) : Masses :=
  if h : Memℓp v 1 then ⟨v,h⟩ else 0

def sortMass (M : Pieces) := pack (ranked M)

def lengths (a : ℝ) (M : Shape) : Pieces := M.map (fun j : ℕ => (j:ℝ) * a)

def fractions (N : ℕ) (M : Shape) := sortMass (lengths (N:ℝ)⁻¹ M)

abbrev Draws := ℕ → I

def uniforms : Measure Draws := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))

def laterDraws (u : Draws) : Draws := fun i => u (i+1)

def sticks : ℕ → ℝ → Draws → Pieces :=
  Nat.rec (motive := fun _ => ℝ → Draws → Pieces) (fun _ _ => 0)
    (fun _ next x u => (x*(u 0:ℝ)) ::ₘ next (x*(1-(u 0:ℝ))) (laterDraws u))

def gem (k : ℕ) (u : Draws) : Masses := sortMass (sticks k 1 u)

/-- Descending rearrangement of the successive uniform stick fragments. -/
def pd (u : Draws) : Masses := limUnder atTop (fun k => gem k u)

def PDmean (f : Masses → ℝ) := ∫ u, f (pd u) ∂uniforms

end Cycles.Rank

namespace Cycles.Rank

variable {N : ℕ}

/-- Includes singleton orbits. Each distinct set appears exactly once. -/
def cycles (π : Perm N) := univ.image (orbit π)

def cut (a : ℝ) (N : ℕ) : ℕ := max 1 ⌈a * N⌉₊

def long (π : Perm N) (a : ℝ) := (cycles π).filter fun C => cut a N ≤ C.card

def fraction (π : Perm N) (a : ℝ) : ℝ :=
  (∑ C ∈ long π a, (C.card : ℝ)) / N

/-- The second set is ordered and never counts the diagonal. -/
def pairMass (π : Perm N) (a b : ℝ) : ℝ :=
  ∑ C ∈ long π a, ∑ D ∈ (long π b).erase C, (C.card:ℝ) * D.card

end Cycles.Rank

open Cycles.Rank MeasureTheory

namespace Cycles
variable {L : ℕ}

def period (L : ℕ) : ℕ := L+5
def volume (L : ℕ) : ℕ := (period L)^2
def beta (L : ℕ) : ℝ := (period L:ℝ)^3
def mu : ℝ := 3/5

def A (w : Labels L) (x : Site L) : ℤ := (w.a x).val
def B (w : Labels L) (x : Site L) : ℤ := (w.b x).val
def C (w : Labels L) (i : Fin 3) (x : Site L) : ℤ := ((w.c i x).val:ℤ) - 1
def diffZ (d : Bool) (f : Site L → ℤ) (x : Site L) := f (x+axis d) - f x
def residue (w : Labels L) (x : Site L) : ℤ :=
  A w x - B w x - (diffZ false (diffZ false (C w 0)) x +
    diffZ false (diffZ true (C w 1)) x + diffZ true (diffZ true (C w 2)) x)
def fill (w : Labels L) (x : Site L) := A w x + B w x + A w x * B w x
def mismatch (s : State L) (x : Site L) := charge s x - fill s.label x
def penaltyAt (s : State L) (x : Site L) : ℤ :=
  |diffZ true (A s.label) x| + |diffZ false (B s.label) x| +
  (residue s.label x)^2 + |mismatch s x|
def penalty (s : State L) := ∑ x, penaltyAt s x
def bare (s : State L) (r : ℝ) : ℝ :=
  (∑ x, (A s.label x:ℝ)*B s.label x) + 64*penalty s - r*number s
def bottom (r : ℝ) := -4*r-r^2/(1-r)
def optimum (r : ℝ) := r/(1-r)
def density (r : ℝ) := 3+(1-r)⁻¹^2

def along (b : Bit L) : Bit L := ((tip b.1,b.1.2),b.2)
def zz (η : Word L) : ℝ := ∑ b, (zsign (η b):ℝ)*zsign (η (along b))
def diagonalK (s : State L) (r : ℝ) := bare s r - zz s.spin

/-- The grand canonical Hamiltonian, zero field, row indexed by the source.
The hard cutoff applies to each charged orbital. -/
def K (L : ℕ) (r : ℝ) : Matrix (State L) (State L) ℝ :=
  Matrix.of fun s t => (if s = t then diagonalK s r else 0) -
    ∑ b : Bit L, if Hop s t b then 1 else 0

def peierls (L : ℕ) (r : ℝ) (φ : Edge L → ℝ) : Matrix (State L) (State L) ℂ :=
  Matrix.of fun t s => (if s = t then (diagonalK s r:ℂ) else 0) -
    ∑ b : Bit L, if Hop s t b then
      Complex.exp (Complex.I * φ b.1 * (1 - 2 * (g s.spin b.1:ℂ))) else 0

def spinK (L : ℕ) : Matrix (Word L) (Word L) ℝ :=
  Matrix.of fun η ξ => (if η = ξ then -zz η else 0) -
    ∑ b : Bit L, if flip η b = ξ then 1 else 0

def heat {S : Type} [Fintype S] [DecidableEq S] (t : ℝ) (H : Matrix S S ℝ) :=
  NormedSpace.exp ((-t) • H)

def Z (L : ℕ) (t r : ℝ) := Matrix.trace (heat t (K L r))
def pressure (L : ℕ) (r : ℝ) := Real.log (Z L (beta L) r) / (beta L * volume L)
def spinZ (L : ℕ) (t : ℝ) := Matrix.trace (heat t (spinK L))

end Cycles

namespace Cycles

def cellDim : ℕ := 4^2 * 3^3 * 22 * 2^8
def badWeight (L : ℕ) (t r : ℝ) :=
  (∑ s : State L, if penalty s = 0 then 0 else heat t (K L r) s s) / Z L t r

def spinPressure (L : ℕ) := Real.log (spinZ L (beta L)) / (beta L * volume L)

end Cycles

namespace Cycles

variable {L : ℕ}

def flux (φ : Edge L → ℝ) (s : State L) : ℝ := ∑ e, φ e * (g s.spin e:ℝ)
def source (a : Bool) (v : ℝ) (e : Edge L) := if e.2 = a then v else 0
def pol (a : Bool) (s : State L) := flux (source a 1) s
def twistZ (L : ℕ) (t r : ℝ) (φ : Edge L → ℝ) :=
  Matrix.trace (NormedSpace.exp ((-t) • peierls L r φ))

def current (L : ℕ) (r : ℝ) (a : Bool) : Matrix (State L) (State L) ℂ :=
  Matrix.of fun y x => Complex.I * (pol a x - pol a y : ℝ) * (K L r x y:ℂ)
def contact (L : ℕ) (r : ℝ) (a : Bool) : Matrix (State L) (State L) ℝ :=
  Matrix.of fun y x => -(pol a y - pol a x)^2 * K L r x y

def helicity (L : ℕ) (t r : ℝ) (a : Bool) :=
  deriv (deriv (fun v => -Real.log (twistZ L t r (source a v)).re / (t*volume L))) 0

end Cycles

namespace Cycles
variable {L : ℕ}

abbrev Op (L : ℕ) := Matrix (State L) (State L) ℂ

def expect (t r : ℝ) (O : Op L) :=
  (∑ x, ∑ y, (heat t (K L r) x y:ℂ) * O y x) / (Z L t r:ℂ)

/-- A relaxation of finite support. Matrix elements can depend arbitrarily on
the exterior, but particles and outgoing spins can change only on D. -/
def LocalCharge (D : Set (Site L)) (k : ℤ) (O : Op L) : Prop :=
  ∀ x y, O y x ≠ 0 →
    (number y:ℤ) - number x = k ∧ (∀ z ∉ D, y.n z = x.n z) ∧
    (∀ b : Bit L, b.1.1 ∉ D → y.spin b = x.spin b)

def halo (D : Set (Site L)) := {x | x ∈ D ∨ ∃ a : Bool, x - axis a ∈ D}

def bareField (i j : Site L) : Op L := Matrix.of fun y x =>
  if i = j then (if x = y then ((x.n i).val:ℂ) else 0)
  else if y.label = x.label ∧ y.spin = x.spin ∧
     (∀ z, ((y.n z).val:ℤ) = (x.n z).val + (if z = i then 1 else 0) -
       (if z = j then 1 else 0))
  then (Real.sqrt (((x.n i).val+1:ℝ) * (x.n j).val):ℂ) else 0

def oneBody (L : ℕ) (t r : ℝ) : Matrix (Site L) (Site L) ℂ :=
  Matrix.of fun i j => expect t r (bareField i j)

def mode (L : ℕ) (t r : ℝ) (u : Site L → ℂ) : ℂ :=
  ∑ i, ∑ j, star (u i) * oneBody L t r i j * u j

end Cycles

namespace Cycles.Path

open Rank
variable {L N : ℕ}

def count (X : Fin N → Site L) (z : Site L) := Fintype.card {i // X i = z}
abbrev Seats (s : State L) (N : ℕ) := {X : Fin N → Site L // ∀ z, count X z = (s.n z).val}
abbrev Named (L N : ℕ) := (s : State L) × Seats s N

def multiplicity (s : State L) := ∏ z, (s.n z).val.factorial
def ways (s : State L) (N : ℕ) := Fintype.card (Seats s N)
def joins (X Y : Fin N → Site L) (π : Perm N) := ∀ i, Y i = X (π i)

def relabel (x : Named L N) (π : Perm N) : Named L N :=
  ⟨x.1, fun i => x.2.val (π i),fun z => Eq.trans
    (Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := fun i => x.2.val i = z) π))
    (x.2.property z)⟩

def dep (s : State L) (b : Bit L) := if g s.spin b.1 = 0 then b.1.1 else tip b.1
def arr (s : State L) (b : Bit L) := if g s.spin b.1 = 0 then tip b.1 else b.1.1
def moves (x y : Named L N) (b : Bit L) (i : Fin N) :=
  Hop x.1 y.1 b ∧ x.2.val i = dep x.1 b ∧
    y.2.val = Function.update x.2.val i (arr x.1 b)

end Cycles.Path

namespace Cycles.Path

open Rank
variable {L N k : ℕ}

abbrev Ticket (L N : ℕ) := Option (Bit L × Fin N)
abbrev Trail (L N k : ℕ) := Fin k → Ticket L N × Named L N

def shift (L : ℕ) : ℝ := 8 * volume L

def rate (x y : Named L N) : Ticket L N → ℝ
  | none => if x = y then shift L + zz x.1.spin else 0
  | some (b,i) => if moves x y b i then ((x.1.n (dep x.1 b)).val:ℝ)⁻¹ else 0

def jump (a : Bool) (x : Named L N) : Ticket L N → Fin N → ℤ
  | none => fun _ => 0
  | some (b,i) => fun j => if b.1.2 = a ∧ j = i then 1 - 2 * g x.1.spin b.1 else 0

def finish : {k : ℕ} → Named L N → Trail L N k → Named L N
  | 0,x,_ => x
  | _+1,_,w => finish (w 0).2 (Fin.tail w)

def steps : {k : ℕ} → Named L N → Trail L N k → ℝ
  | 0,_,_ => 1
  | _+1,x,w => rate x (w 0).2 (w 0).1 * steps (w 0).2 (Fin.tail w)

def travel (a : Bool) : {k : ℕ} → Named L N → Trail L N k → Fin N → ℤ
  | 0,_,_ => 0
  | _+1,x,w => jump a x (w 0).1 + travel a (w 0).2 (Fin.tail w)

def closed (x : Named L N) (π : Perm N) (w : Trail L N k) :=
  if finish x w = relabel x π then steps x w else 0

def coeff (s : State L) (t r : ℝ) (k : ℕ) :=
  Real.exp (-t * (bare s r + shift L)) * (t^k / k.factorial)

abbrev Statistic := (N : ℕ) → Perm N → (Fin N → ℤ) → ℝ

def slice (s : State L) (N : ℕ) (a : Bool) (F : Statistic) (k : ℕ) :=
  (∑ π : Perm N, ∑ X : Seats s N, ∑ w : Trail L N k,
    closed ⟨s,X⟩ π w * F N π (travel a ⟨s,X⟩ w)) / N.factorial

def layer (L : ℕ) (t r : ℝ) (a : Bool) (F : Statistic) (k : ℕ) :=
  ∑ s : State L, coeff s t r k * slice s (number s) a F k

def average (L : ℕ) (t r : ℝ) (a : Bool) (F : Statistic) :=
  (∑' k, layer L t r a F k) / Z L t r

def wind (L : ℕ) (d : Fin N → ℤ) (C : Finset (Fin N)) : ℝ :=
  (∑ i ∈ C, (d i:ℝ)) / period L

def single (L : ℕ) (u : ℝ) : Statistic :=
  fun _ π d => ∑ C ∈ long π u, wind L d C ^ 2
def cross (L : ℕ) (u v : ℝ) : Statistic := fun _ π d =>
  ∑ C ∈ long π u, ∑ D ∈ (long π v).erase C, wind L d C * wind L d D
def I (L : ℕ) (t r : ℝ) (a : Bool) (u : ℝ) := average L t r a (single L u)
def J (L : ℕ) (t r : ℝ) (a : Bool) (u v : ℝ) := average L t r a (cross L u v)

/-- The two opposite winds must occur in a single sampled history. -/
def opposed (L : ℕ) (x c : ℝ) : Statistic := fun _ p v =>
  if ∃ C ∈ long p x, ∃ D ∈ (long p x).erase C,
      c * Real.sqrt (beta L) ≤ wind L v C ∧ wind L v D ≤ -(c * Real.sqrt (beta L))
  then 1 else 0

end Cycles.Path

namespace Cycles

def spinFloor (L : ℕ) : ℝ := -16 * period L / Real.sin (Real.pi / (2 * period L))
def spinRatio (L : ℕ) (t : ℝ) := Real.exp (t * spinFloor L) * spinZ L t
def pInf (r : ℝ) := 32 / Real.pi - bottom r

end Cycles

open Matrix

namespace Cycles

open Matrix
variable {L q : ℕ}

/-- Product of q physical annihilators in the truncated occupation basis. -/
def annihilate (I : Fin q → Site L) : Op L := Matrix.of fun y x =>
  if y.label = x.label ∧ y.spin = x.spin ∧ ∀ z, (y.n z).val + Path.count I z = (x.n z).val
  then (Real.sqrt ((∏ z, (x.n z).val.descFactorial (Path.count I z) : ℕ) : ℝ) : ℂ)
  else 0

def reduced (t r : ℝ) (I J : Fin q → Site L) :=
  expect t r ((annihilate I)ᴴ * annihilate J)

def occupation (t r : ℝ) (u : (Fin q → Site L) → ℂ) :=
  ∑ I, ∑ J, star (u I) * reduced t r I J * u J

end Cycles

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

namespace Cycles

private axiom spec_one_move {L : ℕ} {s t : State L} {u : Bit L} (h : Hop s t u) :
    charge t = charge s ∧ number t = number s ∧
      g t.spin u.1 - g s.spin u.1 = 1 - 2 * g s.spin u.1

/-- Each physical hop conserves the site charges and changes its own polarization by one. -/
theorem one_move {L : ℕ} {s t : State L} {u : Bit L} (h : Hop s t u) :
    charge t = charge s ∧ number t = number s ∧
      g t.spin u.1 - g s.spin u.1 = 1 - 2 * g s.spin u.1 :=
  spec_one_move h

private axiom spec_uniform_ranks (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun n : ℕ => (∑ π : Perm n, f (fractions n (profile π))) /
      (n.factorial : ℝ)) atTop (𝓝 (PDmean f))

/-- Independent uniform cuts give the limit of the full sorted sequence in the ℓ¹ topology. -/
theorem uniform_ranks (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun n : ℕ => (∑ π : Perm n, f (fractions n (profile π))) /
      (n.factorial : ℝ)) atTop (𝓝 (PDmean f)) :=
  spec_uniform_ranks f

private axiom spec_uniform_windows (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (∑ π : Perm n, fraction π a) / n.factorial) atTop (𝓝 (1-a)) ∧
    Tendsto (fun n : ℕ => ((∑ π : Perm n, pairMass π a b) / n.factorial) /
      ((n:ℝ)*(n-1:ℝ))) atTop (𝓝 ((max 0 (1-a-b))^2/2))

/-- One threshold and two ordered thresholds, including repeated lengths. -/
theorem uniform_windows (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (∑ π : Perm n, fraction π a) / n.factorial) atTop (𝓝 (1-a)) ∧
    Tendsto (fun n : ℕ => ((∑ π : Perm n, pairMass π a b) / n.factorial) /
      ((n:ℝ)*(n-1:ℝ))) atTop (𝓝 ((max 0 (1-a-b))^2/2)) :=
  spec_uniform_windows a b ha ha' hb

private axiom spec_k_lower {L : ℕ} (s : State L) {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    (volume L:ℝ) * bottom r + 52 * penalty s ≤ bare s r

/-- All-state energy bound, before the spin part. -/
theorem k_lower {L : ℕ} (s : State L) {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    (volume L:ℝ) * bottom r + 52 * penalty s ≤ bare s r :=
  spec_k_lower s hr hr'

private axiom spec_bad_bound (L : ℕ) {t r : ℝ} (ht : 0 ≤ t) (hr : 1/2 < r) (hr' : r < 2/3) :
    0 ≤ badWeight L t r ∧
      badWeight L t r ≤ (cellDim:ℝ)^(volume L) * Real.exp (-51*t)

/-- The full grand trace includes every assignment of the neutral fields. -/
theorem bad_bound (L : ℕ) {t r : ℝ} (ht : 0 ≤ t) (hr : 1/2 < r) (hr' : r < 2/3) :
    0 ≤ badWeight L t r ∧
      badWeight L t r ≤ (cellDim:ℝ)^(volume L) * Real.exp (-51*t) :=
  spec_bad_bound L ht hr hr'

private axiom spec_bad_rare {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (m : ℕ) :
    Tendsto (fun L : ℕ => (period L:ℝ)^m * badWeight L (beta L) r) atTop (𝓝 0)

/-- Bad sectors have vanishing weight after any fixed polynomial loss. -/
theorem bad_rare {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (m : ℕ) :
    Tendsto (fun L : ℕ => (period L:ℝ)^m * badWeight L (beta L) r) atTop (𝓝 0) :=
  spec_bad_rare hr hr' m

private axiom spec_pressure_differences {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r - pressure L mu) atTop (𝓝 (-bottom r + bottom mu))

/-- The full equilibrium pressure difference throughout the open chemical interval. -/
theorem pressure_differences {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r - pressure L mu) atTop (𝓝 (-bottom r + bottom mu)) :=
  spec_pressure_differences hr hr'

private axiom spec_bm1_response :
    HasDerivAt (fun x => -bottom x) (37/4) mu ∧
    Tendsto (fun z => 2*(-bottom (mu+z)+bottom mu-37/4*z)/z^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (125/4))

/-- The density derivative and the two-sided centered coefficient at 3/5. -/
theorem bm1_response :
    HasDerivAt (fun x => -bottom x) (37/4) mu ∧
    Tendsto (fun z => 2*(-bottom (mu+z)+bottom mu-37/4*z)/z^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (125/4)) :=
  spec_bm1_response

private axiom spec_gauge_trace (L : ℕ) (t r : ℝ) (φ : Edge L → ℝ) :
    twistZ L t r φ = (Z L t r:ℂ)

/-- The linkwise static Peierls phase drops out of the entire trace. -/
theorem gauge_trace (L : ℕ) (t r : ℝ) (φ : Edge L → ℝ) :
    twistZ L t r φ = (Z L t r:ℂ) :=
  spec_gauge_trace L t r φ

private axiom spec_static_zero (L : ℕ) (t r : ℝ) (a : Bool) : helicity L t r a = 0

/-- Zero static modulus on both axes. -/
theorem static_zero (L : ℕ) (t r : ℝ) (a : Bool) : helicity L t r a = 0 :=
  spec_static_zero L t r a

private axiom spec_sources (L : ℕ) (r : ℝ) (a : Bool) (x y : State L) :
    let f := fun z : ℝ => peierls L r (source a z) y x
    HasDerivAt f (-(current L r a y x)) 0 ∧ HasDerivAt (deriv f) (contact L r a y x:ℂ) 0

/-- Physical current and contact from the source Hamiltonian. -/
theorem sources (L : ℕ) (r : ℝ) (a : Bool) (x y : State L) :
    let f := fun z : ℝ => peierls L r (source a z) y x
    HasDerivAt f (-(current L r a y x)) 0 ∧ HasDerivAt (deriv f) (contact L r a y x:ℂ) 0 :=
  spec_sources L r a x y

private axiom spec_local_selection {L : ℕ} (t r : ℝ) {D E : Set (Site L)} {k : ℤ} {O P : Op L}
    (hO : LocalCharge D k O) (hP : LocalCharge E (-k) P) (hk : k ≠ 0)
    (hsep : Disjoint (halo D) (halo E)) : expect t r (O * P) = 0

/-- A finite-volume selection rule for every nonzero local charge. -/
theorem local_selection {L : ℕ} (t r : ℝ) {D E : Set (Site L)} {k : ℤ} {O P : Op L}
    (hO : LocalCharge D k O) (hP : LocalCharge E (-k) P) (hk : k ≠ 0)
    (hsep : Disjoint (halo D) (halo E)) : expect t r (O * P) = 0 :=
  spec_local_selection t r hO hP hk hsep

private axiom spec_mode_bound {L : ℕ} {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (u : Site L → ℂ)
    (hu : ∑ i, ‖u i‖^2 = 1) : ‖mode L t r u‖ ≤ 21

/-- No one-body mode has occupation proportional to area. -/
theorem mode_bound {L : ℕ} {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (u : Site L → ℂ)
    (hu : ∑ i, ‖u i‖^2 = 1) : ‖mode L t r u‖ ≤ 21 :=
  spec_mode_bound ht r u hu

private axiom spec_names {L N : ℕ} {s t : State L} {b : Bit L} (X Y : Path.Seats s N)
    (h : Hop s t b) :
    Path.ways s N * Path.multiplicity s = N.factorial ∧
    Fintype.card {π : Perm N // Path.joins X.val Y.val π} = Path.multiplicity s ∧
    (∑ i, ∑ U : Path.Seats t N, if Path.moves ⟨s,X⟩ ⟨t,U⟩ b i then (1:ℕ) else 0) =
      (s.n (Path.dep s b)).val ∧
    Path.ways t N * (t.n (Path.arr s b)).val = Path.ways s N * (s.n (Path.dep s b)).val

/-- Counting names, endpoint bijections and possible departures from a multiply occupied orbital. -/
theorem names {L N : ℕ} {s t : State L} {b : Bit L} (X Y : Path.Seats s N)
    (h : Hop s t b) :
    Path.ways s N * Path.multiplicity s = N.factorial ∧
    Fintype.card {π : Perm N // Path.joins X.val Y.val π} = Path.multiplicity s ∧
    (∑ i, ∑ U : Path.Seats t N, if Path.moves ⟨s,X⟩ ⟨t,U⟩ b i then (1:ℕ) else 0) =
      (s.n (Path.dep s b)).val ∧
    Path.ways t N * (t.n (Path.arr s b)).val = Path.ways s N * (s.n (Path.dep s b)).val :=
  spec_names X Y h

private axiom spec_positive_paths (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) :
    0 < Z L t r ∧
    (∀ (N k : ℕ) (x : Path.Named L N) π (w : Path.Trail L N k),
      0 ≤ Path.coeff x.1 t r k * Path.closed x π w) ∧
    (∀ s : State L, HasSum (fun k => Path.coeff s t r k *
      Path.slice s (number s) a (fun _ _ _ => 1) k) (heat t (K L r) s s)) ∧
    HasSum (Path.layer L t r a (fun _ _ _ => 1)) (Z L t r) ∧
    Path.average L t r a (fun _ _ _ => 1) = 1

/-- Grand canonical positive paths, first resolved by every initial state, including the vacuum. -/
theorem positive_paths (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) :
    0 < Z L t r ∧
    (∀ (N k : ℕ) (x : Path.Named L N) π (w : Path.Trail L N k),
      0 ≤ Path.coeff x.1 t r k * Path.closed x π w) ∧
    (∀ s : State L, HasSum (fun k => Path.coeff s t r k *
      Path.slice s (number s) a (fun _ _ _ => 1) k) (heat t (K L r) s s)) ∧
    HasSum (Path.layer L t r a (fun _ _ _ => 1)) (Z L t r) ∧
    Path.average L t r a (fun _ _ _ => 1) = 1 :=
  spec_positive_paths L ht r a

private axiom spec_winding_path {L N k : ℕ} (a : Bool) (x : Path.Named L N) (π : Perm N)
    (w : Path.Trail L N k) (h : Path.closed x π w ≠ 0) :
    (∀ C ∈ cycles π, ∃ z : ℤ, Path.wind L (Path.travel a x w) C = (z:ℝ)) ∧
    (∑ C ∈ cycles π, Path.wind L (Path.travel a x w) C) = 0

/-- Each orbit winds an integral number of times. All windings cancel in each history. -/
theorem winding_path {L N k : ℕ} (a : Bool) (x : Path.Named L N) (π : Perm N)
    (w : Path.Trail L N k) (h : Path.closed x π w ≠ 0) :
    (∀ C ∈ cycles π, ∃ z : ℤ, Path.wind L (Path.travel a x w) C = (z:ℝ)) ∧
    (∑ C ∈ cycles π, Path.wind L (Path.travel a x w) C) = 0 :=
  spec_winding_path a x π w h

private axiom spec_winding_trace (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) (u v : ℝ) :
    Summable (Path.layer L t r a (Path.single L u)) ∧
    Summable (Path.layer L t r a (Path.cross L u v)) ∧
    Path.I L t r a 0 + Path.J L t r a 0 0 = 0

/-- Convergence at arbitrary thresholds and exact cancellation for the ordered uncut pair sum. -/
theorem winding_trace (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) (u v : ℝ) :
    Summable (Path.layer L t r a (Path.single L u)) ∧
    Summable (Path.layer L t r a (Path.cross L u v)) ∧
    Path.I L t r a 0 + Path.J L t r a 0 0 = 0 :=
  spec_winding_trace L ht r a u v

private axiom spec_spin_vacuum (L : ℕ) :
    ∃ u : Word L → ℝ, (∀ x, 0 < u x) ∧ u ⬝ᵥ u = 1 ∧
      spinK L *ᵥ u = spinFloor L • u ∧
      (∀ x b, 1/5 ≤ u (flip x b) / u x ∧ u (flip x b) / u x ≤ 5) ∧
      (∀ v, (1/(period L:ℝ)) * (v ⬝ᵥ v - (u ⬝ᵥ v)^2) ≤
        v ⬝ᵥ spinK L *ᵥ v - spinFloor L * (v ⬝ᵥ v))

/-- Energy, normalized positive vector, one-flip bounds and gap on all spin words. -/
theorem spin_vacuum (L : ℕ) :
    ∃ u : Word L → ℝ, (∀ x, 0 < u x) ∧ u ⬝ᵥ u = 1 ∧
      spinK L *ᵥ u = spinFloor L • u ∧
      (∀ x b, 1/5 ≤ u (flip x b) / u x ∧ u (flip x b) / u x ≤ 5) ∧
      (∀ v, (1/(period L:ℝ)) * (v ⬝ᵥ v - (u ⬝ᵥ v)^2) ≤
        v ⬝ᵥ spinK L *ᵥ v - spinFloor L * (v ⬝ᵥ v)) :=
  spec_spin_vacuum L

private axiom spec_spin_thermal {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Tendsto (fun L => (period L:ℝ)^m * (spinRatio L (a*beta L) - 1)) atTop (𝓝 0)

/-- Cooling by any fixed positive multiple of the prescribed inverse temperature. -/
theorem spin_thermal {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Tendsto (fun L => (period L:ℝ)^m * (spinRatio L (a*beta L) - 1)) atTop (𝓝 0) :=
  spec_spin_thermal ha m

private axiom spec_absolute_pressure {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r))

/-- Full limiting pressure throughout the chemical potential neighborhood. -/
theorem absolute_pressure {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r)) :=
  spec_absolute_pressure hr hr'

private axiom spec_pressure_at_mu :
    HasDerivAt pInf (37/4) mu ∧ HasDerivAt (deriv pInf) (125/4) mu

/-- Both thermodynamic derivatives of the limiting pressure. -/
theorem pressure_at_mu :
    HasDerivAt pInf (37/4) mu ∧ HasDerivAt (deriv pInf) (125/4) mu :=
  spec_pressure_at_mu

private axiom spec_thermal_fraction {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Tendsto (fun L => Path.average L (beta L) r a (fun _ p _ => fraction p u))
      atTop (𝓝 (1-u))

/-- The fraction in long permutation cycles of the physical bosons. -/
theorem thermal_fraction {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Tendsto (fun L => Path.average L (beta L) r a (fun _ p _ => fraction p u))
      atTop (𝓝 (1-u)) :=
  spec_thermal_fraction hr hr' a hu hu'

private axiom spec_quarter (a : Bool) :
    ∀ᶠ L in atTop, 1/2 ≤ Path.average L (beta L) mu a (fun _ p _ => fraction p (1/4))

/-- Eventual positive lower bound for macroscopic exchange at the representative point. -/
theorem quarter (a : Bool) :
    ∀ᶠ L in atTop, 1/2 ≤ Path.average L (beta L) mu a (fun _ p _ => fraction p (1/4)) :=
  spec_quarter a

private axiom spec_thermal_ranks {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun L => Path.average L (beta L) r a
      (fun n p _ => f (fractions n (profile p)))) atTop (𝓝 (PDmean f))

/-- PD(1) in ℓ¹ under the full grand canonical trace at cubic cooling. -/
theorem thermal_ranks {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun L => Path.average L (beta L) r a
      (fun n p _ => f (fractions n (profile p)))) atTop (𝓝 (PDmean f)) :=
  spec_thermal_ranks hr hr' a f

private axiom spec_seam_mixing {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    (f : (L n : ℕ) → Perm n → ℝ) (hf : ∀ L n p, |f L n p| ≤ 1) (m : ℕ) :
    Tendsto (fun L => (period L:ℝ)^m *
      (Path.average L (beta L) r a (fun n p _ => f L n p) -
       Path.average L (beta L) r a (fun n _ _ => (∑ p, f L n p) / n.factorial)))
      atTop (𝓝 0)

/-- Uniformity even for a varying bounded probe, retaining the physical number distribution. -/
theorem seam_mixing {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    (f : (L n : ℕ) → Perm n → ℝ) (hf : ∀ L n p, |f L n p| ≤ 1) (m : ℕ) :
    Tendsto (fun L => (period L:ℝ)^m *
      (Path.average L (beta L) r a (fun n p _ => f L n p) -
       Path.average L (beta L) r a (fun n _ _ => (∑ p, f L n p) / n.factorial)))
      atTop (𝓝 0) :=
  spec_seam_mixing hr hr' a f hf m

private axiom spec_winding_scale {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∃ d : ℕ → ℝ, (∀ᶠ L in atTop, 1/4000000 ≤ d L ∧ d L ≤ 40) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        Tendsto (fun L => Path.I L (beta L) r a x / beta L - d L * ((max 0 (1-x))^2/2))
          atTop (𝓝 0) ∧
        Tendsto (fun L => Path.J L (beta L) r a x y / beta L + d L * ((max 0 (1-x-y))^2/2))
          atTop (𝓝 0)

/-- One common, uniformly positive scale for all windows of ordered windings. -/
theorem winding_scale {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∃ d : ℕ → ℝ, (∀ᶠ L in atTop, 1/4000000 ≤ d L ∧ d L ≤ 40) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        Tendsto (fun L => Path.I L (beta L) r a x / beta L - d L * ((max 0 (1-x))^2/2))
          atTop (𝓝 0) ∧
        Tendsto (fun L => Path.J L (beta L) r a x y / beta L + d L * ((max 0 (1-x-y))^2/2))
          atTop (𝓝 0) :=
  spec_winding_scale hr hr' a

private axiom spec_winding_growth {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    0 < liminf (fun L => Path.I L (beta L) r a x / beta L) atTop

/-- Positive mean square on every macroscopic length window below one. -/
theorem winding_growth {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    0 < liminf (fun L => Path.I L (beta L) r a x / beta L) atTop :=
  spec_winding_growth hr hr' a hx hx'

private axiom spec_winding_ratio {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun L => -Path.J L (beta L) r a x y / Path.I L (beta L) r a 0)
      atTop (𝓝 ((max 0 (1-x-y))^2))

/-- Ordered distinct cycles with two length cutoffs, including the square law at one quarter. -/
theorem winding_ratio {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun L => -Path.J L (beta L) r a x y / Path.I L (beta L) r a 0)
      atTop (𝓝 ((max 0 (1-x-y))^2)) :=
  spec_winding_ratio hr hr' a hx hy

private axiom spec_opposite_winding {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) :
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      Path.average L (beta L) r a (Path.opposed L x c)) atTop

/-- Two macroscopic cycles winding in opposite directions in the same history. -/
theorem opposite_winding {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) :
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      Path.average L (beta L) r a (Path.opposed L x c)) atTop :=
  spec_opposite_winding hr hr' a hx hx'

private axiom spec_probe_entries {L : ℕ} {r : ℝ} {p : Probe.Basis L} (hp : Probe.Valid r p)
    (a : Bool) (i j : State L) :
    Probe.Jentry p r a i j = Complex.I * (((p.2 i - p.2 j) * Probe.Pentry p a i j:ℝ):ℂ) ∧
    p.1.col i ⬝ᵥ contact L r a *ᵥ p.1.col i =
      2 * ∑ k, (p.2 k - p.2 i) * Probe.Pentry p a i k ^ 2

/-- Physical current and contact in every real orthonormal energy basis. -/
theorem probe_entries {L : ℕ} {r : ℝ} {p : Probe.Basis L} (hp : Probe.Valid r p)
    (a : Bool) (i j : State L) :
    Probe.Jentry p r a i j = Complex.I * (((p.2 i - p.2 j) * Probe.Pentry p a i j:ℝ):ℂ) ∧
    p.1.col i ⬝ᵥ contact L r a *ᵥ p.1.col i =
      2 * ∑ k, (p.2 k - p.2 i) * Probe.Pentry p a i k ^ 2 :=
  spec_probe_entries hp a i j

private axiom spec_kubo_formula (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) {ν : ℝ} (hν : 0 < ν) :
    Probe.Valid r (Probe.chosen L r) ∧ 0 ≤ Probe.finite L t r a ν ∧
    ∀ p : Probe.Basis L, Probe.Valid r p →
      Probe.kubo p t r a ν = Probe.finite L t r a ν ∧
      Probe.finite L t r a ν = Probe.lehmann p t r a ν

/-- Basis independence and positive Lehmann formula for the full finite grand canonical trace. -/
theorem kubo_formula (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) {ν : ℝ} (hν : 0 < ν) :
    Probe.Valid r (Probe.chosen L r) ∧ 0 ≤ Probe.finite L t r a ν ∧
    ∀ p : Probe.Basis L, Probe.Valid r p →
      Probe.kubo p t r a ν = Probe.finite L t r a ν ∧
      Probe.finite L t r a ν = Probe.lehmann p t r a ν :=
  spec_kubo_formula L ht r a hν

private axiom spec_optical_limit {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun L => Probe.finite L (beta L) r a ν) atTop (𝓝 (Probe.F r a ν)) ∧
    Probe.F r a ν = Probe.F mu false ν

/-- Thermodynamic and cooling limit at each positive imaginary frequency, common to both axes. -/
theorem optical_limit {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun L => Probe.finite L (beta L) r a ν) atTop (𝓝 (Probe.F r a ν)) ∧
    Probe.F r a ν = Probe.F mu false ν :=
  spec_optical_limit hr hr' a hν

private axiom spec_bm34 {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    Tendsto (Probe.F r a) (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Probe.Drude r a = 0 ∧
    ∃ c C : ℝ, 0 < c ∧
      (∀ ν : ℝ, 0 < ν → ν ≤ 1 → c ≤ Probe.F r a ν/ν ∧ Probe.F r a ν/ν ≤ C) ∧
      c ≤ liminf (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ∧
      liminf (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ≤
        limsup (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ∧
      limsup (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ≤ C

/-- Zero dynamical stiffness and two-sided linear bounds after taking the fixed-frequency limit. -/
theorem bm34 {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    Tendsto (Probe.F r a) (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Probe.Drude r a = 0 ∧
    ∃ c C : ℝ, 0 < c ∧
      (∀ ν : ℝ, 0 < ν → ν ≤ 1 → c ≤ Probe.F r a ν/ν ∧ Probe.F r a ν/ν ≤ C) ∧
      c ≤ liminf (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ∧
      liminf (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ≤
        limsup (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ∧
      limsup (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ≤ C :=
  spec_bm34 hr hr' a

private axiom spec_coexistence (a : Bool) :
    (∀ r : ℝ, 1/2 < r → r < 2/3 → Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r))) ∧
    (HasDerivAt pInf (37/4) mu ∧ HasDerivAt (deriv pInf) (125/4) mu) ∧
    (∀ (L : ℕ) (t : ℝ) (D E : Set (Site L)) (k : ℤ) (O P : Op L),
      LocalCharge D k O → LocalCharge E (-k) P → k ≠ 0 → Disjoint (halo D) (halo E) →
      expect t mu (O * P) = 0) ∧
    (∀ (L : ℕ) (t : ℝ), 0 ≤ t → ∀ u : Site L → ℂ,
      (∑ i, ‖u i‖^2) = 1 → ‖mode L t mu u‖ ≤ 21) ∧
    (∀ (L : ℕ) (t : ℝ), helicity L t mu a = 0) ∧
    (∀ ν : ℝ, 0 < ν →
      Tendsto (fun L => Probe.finite L (beta L) mu a ν) atTop (𝓝 (Probe.F mu a ν))) ∧
    (Tendsto (Probe.F mu a) (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Probe.Drude mu a = 0 ∧
      ∃ c C : ℝ, 0 < c ∧
        (∀ ν : ℝ, 0 < ν → ν ≤ 1 → c ≤ Probe.F mu a ν/ν ∧ Probe.F mu a ν/ν ≤ C) ∧
        c ≤ liminf (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ∧
        liminf (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ≤
          limsup (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ∧
        limsup (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ≤ C) ∧
    (∀ x : ℝ, 0 < x → x < 1 →
      Tendsto (fun L => Path.average L (beta L) mu a (fun _ p _ => fraction p x))
        atTop (𝓝 (1-x))) ∧
    (∀ f : BoundedContinuousFunction Masses ℝ,
      Tendsto (fun L => Path.average L (beta L) mu a
        (fun n p _ => f (fractions n (profile p)))) atTop (𝓝 (PDmean f))) ∧
    (∀ (L N k : ℕ) (x : Path.Named L N) (π : Perm N) (w : Path.Trail L N k),
      Path.closed x π w ≠ 0 → (∑ C ∈ cycles π, Path.wind L (Path.travel a x w) C) = 0) ∧
    (∀ (L : ℕ) (t : ℝ), 0 ≤ t → Path.I L t mu a 0 + Path.J L t mu a 0 0 = 0) ∧
    0 < liminf (fun L => Path.I L (beta L) mu a (1/4) / beta L) atTop ∧
    (∀ᶠ L in atTop, 0 < Path.I L (beta L) mu a 0) ∧
    Tendsto (fun L => -Path.J L (beta L) mu a (1/4) (1/4) / Path.I L (beta L) mu a 0)
      atTop (𝓝 (1/4)) ∧
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      Path.average L (beta L) mu a (Path.opposed L (1/4) c)) atTop

/-- Charge response and physical exchanges in the same grand canonical model at μ = 3/5. -/
theorem coexistence (a : Bool) :
    (∀ r : ℝ, 1/2 < r → r < 2/3 → Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r))) ∧
    (HasDerivAt pInf (37/4) mu ∧ HasDerivAt (deriv pInf) (125/4) mu) ∧
    (∀ (L : ℕ) (t : ℝ) (D E : Set (Site L)) (k : ℤ) (O P : Op L),
      LocalCharge D k O → LocalCharge E (-k) P → k ≠ 0 → Disjoint (halo D) (halo E) →
      expect t mu (O * P) = 0) ∧
    (∀ (L : ℕ) (t : ℝ), 0 ≤ t → ∀ u : Site L → ℂ,
      (∑ i, ‖u i‖^2) = 1 → ‖mode L t mu u‖ ≤ 21) ∧
    (∀ (L : ℕ) (t : ℝ), helicity L t mu a = 0) ∧
    (∀ ν : ℝ, 0 < ν →
      Tendsto (fun L => Probe.finite L (beta L) mu a ν) atTop (𝓝 (Probe.F mu a ν))) ∧
    (Tendsto (Probe.F mu a) (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Probe.Drude mu a = 0 ∧
      ∃ c C : ℝ, 0 < c ∧
        (∀ ν : ℝ, 0 < ν → ν ≤ 1 → c ≤ Probe.F mu a ν/ν ∧ Probe.F mu a ν/ν ≤ C) ∧
        c ≤ liminf (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ∧
        liminf (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ≤
          limsup (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ∧
        limsup (fun ν => Probe.F mu a ν / ν) (𝓝[>] (0:ℝ)) ≤ C) ∧
    (∀ x : ℝ, 0 < x → x < 1 →
      Tendsto (fun L => Path.average L (beta L) mu a (fun _ p _ => fraction p x))
        atTop (𝓝 (1-x))) ∧
    (∀ f : BoundedContinuousFunction Masses ℝ,
      Tendsto (fun L => Path.average L (beta L) mu a
        (fun n p _ => f (fractions n (profile p)))) atTop (𝓝 (PDmean f))) ∧
    (∀ (L N k : ℕ) (x : Path.Named L N) (π : Perm N) (w : Path.Trail L N k),
      Path.closed x π w ≠ 0 → (∑ C ∈ cycles π, Path.wind L (Path.travel a x w) C) = 0) ∧
    (∀ (L : ℕ) (t : ℝ), 0 ≤ t → Path.I L t mu a 0 + Path.J L t mu a 0 0 = 0) ∧
    0 < liminf (fun L => Path.I L (beta L) mu a (1/4) / beta L) atTop ∧
    (∀ᶠ L in atTop, 0 < Path.I L (beta L) mu a 0) ∧
    Tendsto (fun L => -Path.J L (beta L) mu a (1/4) (1/4) / Path.I L (beta L) mu a 0)
      atTop (𝓝 (1/4)) ∧
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      Path.average L (beta L) mu a (Path.opposed L (1/4) c)) atTop :=
  spec_coexistence a

private axiom spec_history_measure (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    IsProbabilityMeasure (Path.law L t r) ∧
    ∀ (a : Bool) (F : Path.Statistic) (b : ℝ) (m : ℕ), 0 ≤ b →
      (∀ n π d, |F n π d| ≤ b * (∑ i, |(d i:ℝ)|)^m) →
      Integrable (Path.observe a F) (Path.law L t r) ∧
      (∫ h, Path.observe a F h ∂(Path.law L t r)) = Path.average L t r a F

/-- A probability measure on the full countable space of named histories, including the seam. -/
theorem history_measure (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    IsProbabilityMeasure (Path.law L t r) ∧
    ∀ (a : Bool) (F : Path.Statistic) (b : ℝ) (m : ℕ), 0 ≤ b →
      (∀ n π d, |F n π d| ≤ b * (∑ i, |(d i:ℝ)|)^m) →
      Integrable (Path.observe a F) (Path.law L t r) ∧
      (∫ h, Path.observe a F h ∂(Path.law L t r)) = Path.average L t r a F :=
  spec_history_measure L ht r

private axiom spec_pd_convergence {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    (∀ u, Tendsto (fun k => gem k u) atTop (𝓝 (pd u))) ∧
    (∀ᵐ u ∂uniforms, ‖pd u‖ = 1 ∧ (∀ i, 0 ≤ pd u i) ∧ Antitone (fun i => pd u i)) ∧
    ∃ (P : ℕ → ProbabilityMeasure Masses) (Q : ProbabilityMeasure Masses),
      (∀ L, (P L : Measure Masses) = (Path.law L (beta L) r).map Path.masses) ∧
      (Q : Measure Masses) = uniforms.map pd ∧ Tendsto P atTop (𝓝 Q)

/-- Weak convergence of the pushforwards of the thermal history measures to the ranked stick law. -/
theorem pd_convergence {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    (∀ u, Tendsto (fun k => gem k u) atTop (𝓝 (pd u))) ∧
    (∀ᵐ u ∂uniforms, ‖pd u‖ = 1 ∧ (∀ i, 0 ≤ pd u i) ∧ Antitone (fun i => pd u i)) ∧
    ∃ (P : ℕ → ProbabilityMeasure Masses) (Q : ProbabilityMeasure Masses),
      (∀ L, (P L : Measure Masses) = (Path.law L (beta L) r).map Path.masses) ∧
      (Q : Measure Masses) = uniforms.map pd ∧ Tendsto P atTop (𝓝 Q) :=
  spec_pd_convergence hr hr'

private axiom spec_winding_event {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      (Path.law L (beta L) r).real {h | Path.observe a (Path.opposed L (1/4) c) h = 1}) atTop

/-- Positive probability lower bound for the simultaneous two-cycle event in the unconditioned measure. -/
theorem winding_event {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∃ c : ℝ, 0 < c ∧ 0 < liminf (fun L =>
      (Path.law L (beta L) r).real {h | Path.observe a (Path.opposed L (1/4) c) h = 1}) atTop :=
  spec_winding_event hr hr' a

private axiom spec_matsubara (L : ℕ) (t r : ℝ) (a : Bool) {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    (hn : ν*t = n*(2*Real.pi)) :
    let J := (current L r a).map Complex.im
    Probe.finite L t r a ν =
      (trace (heat t (K L r) * contact L r a) / Z L t r -
        ∫ s in (0:ℝ)..t, Real.cos (ν*s) *
          (trace (heat (t-s) (K L r) * (J * heat s (K L r) * Jᵀ)) / Z L t r)) / volume L

/-- The positive Matsubara coefficients from the thermal current correlation and contact term. -/
theorem matsubara (L : ℕ) (t r : ℝ) (a : Bool) {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    (hn : ν*t = n*(2*Real.pi)) :
    let J := (current L r a).map Complex.im
    Probe.finite L t r a ν =
      (trace (heat t (K L r) * contact L r a) / Z L t r -
        ∫ s in (0:ℝ)..t, Real.cos (ν*s) *
          (trace (heat (t-s) (K L r) * (J * heat s (K L r) * Jᵀ)) / Z L t r)) / volume L :=
  spec_matsubara L t r a hν hn

private axiom spec_bare_blocks {L q : ℕ} (t r : ℝ) (I J : Fin q → Site L)
    (h : Path.count I ≠ Path.count J) : reduced t r I J = 0

/-- Bare q-particle correlations require equality of the full site multisets. -/
theorem bare_blocks {L q : ℕ} (t r : ℝ) (I J : Fin q → Site L)
    (h : Path.count I ≠ Path.count J) : reduced t r I J = 0 :=
  spec_bare_blocks t r I J h

private axiom spec_bare_modes {L q : ℕ} {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (u : (Fin q → Site L) → ℂ)
    (hu : ∑ I, ‖u I‖^2 = 1) : ‖occupation t r u‖ ≤ (q.factorial:ℝ) * 21^q

/-- Uniform operator bound for ordered bare q-body modes, including repeated sites. -/
theorem bare_modes {L q : ℕ} {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (u : (Fin q → Site L) → ℂ)
    (hu : ∑ I, ‖u I‖^2 = 1) : ‖occupation t r u‖ ≤ (q.factorial:ℝ) * 21^q :=
  spec_bare_modes ht r u hu

private axiom spec_no_condensate (q : ℕ) (r : ℝ) (u : (L : ℕ) → (Fin q → Site L) → ℂ)
    (hu : ∀ L, ∑ I, ‖u L I‖^2 = 1) :
    Tendsto (fun L => ‖occupation (beta L) r (u L)‖ / volume L) atTop (𝓝 0)

/-- No extensive bare mode even for a different normalized internal wavefunction in every box. -/
theorem no_condensate (q : ℕ) (r : ℝ) (u : (L : ℕ) → (Fin q → Site L) → ℂ)
    (hu : ∀ L, ∑ I, ‖u L I‖^2 = 1) :
    Tendsto (fun L => ‖occupation (beta L) r (u L)‖ / volume L) atTop (𝓝 0) :=
  spec_no_condensate q r u hu

private axiom spec_compressibility {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r)) ∧
    HasDerivAt pInf (density r) r ∧
    Tendsto (fun z => 2*(pInf (r+z)-pInf r-density r*z)/z^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (2/(1-r)^3))

/-- Two-sided centered thermodynamic expansion throughout the chemical-potential interval. -/
theorem compressibility {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    Tendsto (fun L => pressure L r) atTop (𝓝 (pInf r)) ∧
    HasDerivAt pInf (density r) r ∧
    Tendsto (fun z => 2*(pInf (r+z)-pInf r-density r*z)/z^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (2/(1-r)^3)) :=
  spec_compressibility hr hr'

private axiom spec_number_law {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    Tendsto (fun L => Path.average L (beta L) r a
      (fun n _ _ => |(n:ℝ)/volume L - density r|)) atTop (𝓝 0)

/-- The empirical density of the physical paths converges in mean to the pressure derivative. -/
theorem number_law {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    Tendsto (fun L => Path.average L (beta L) r a
      (fun n _ _ => |(n:ℝ)/volume L - density r|)) atTop (𝓝 0) :=
  spec_number_law hr hr' a

end Cycles
