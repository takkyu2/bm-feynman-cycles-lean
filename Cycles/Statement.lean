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
