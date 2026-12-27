module

public import Cycles.Lower

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Tile

/- An exact integer-realization construction for zero-penalty label fields.
Work with numerators in the full cyclic ring, including composite periods.
There is no inverse of 2 in this argument. -/

variable {L : ℕ}

def reprZ (x : Coord L) : ℤ :=
  if 2*x.val < period L then ↑x.val else (x.val:ℤ) - period L

theorem repr_bounds (x : Coord L) :
    -(period L:ℤ) ≤ 2*reprZ x ∧ 2*reprZ x < (period L:ℤ) := by
  have hh : x.val < period L := x.val_lt
  unfold reprZ
  split <;> omega

@[simp] theorem repr_cast (x : Coord L) : (reprZ x : Coord L) = x := by
  unfold reprZ
  have hz : (↑(period L):Coord L) = 0 := ZMod.natCast_self (L+5)
  split <;> simp only [Int.cast_sub,Int.cast_natCast,hz,sub_zero,ZMod.natCast_zmod_val]

def curve (k : ℤ) (x : Coord L) : Coord L := -k*x*(x-1)
def f (k : ℤ) (x : Coord L) : ℤ := reprZ (curve k x)
def U (k : ℤ) (x y : Coord L) : ℤ := reprZ (y * curve k x)

def row (k : ℤ) (x : Coord L) :=
  2*k + ((f k (x+1+1) - f k (x+1)) - (f k (x+1) - f k x))

def diag (k : ℤ) (x y : Coord L) := f k x - (U k x (y+1) - U k x y)
def off (k : ℤ) (x y : Coord L) :=
  (U k (x+1) y - U k x y) - (U k (y+1) x - U k y x)

theorem row_dvd (k : ℤ) (x : Coord L) : (period L:ℤ) ∣ row k x := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (L+5)).mp
  change (row k x : Coord L) = 0
  simp only [row,f,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,repr_cast]
  unfold curve
  ring

theorem diag_dvd (k : ℤ) (x y : Coord L) : (period L:ℤ) ∣ diag k x y := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (L+5)).mp
  change (diag k x y : Coord L) = 0
  simp only [diag,f,U,Int.cast_sub,repr_cast]
  ring

theorem off_dvd (k : ℤ) (x y : Coord L) : (period L:ℤ) ∣ off k x y := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (L+5)).mp
  change (off k x y : Coord L) = 0
  simp only [off,U,Int.cast_sub,repr_cast]
  unfold curve
  ring

theorem digit {n : ℤ} (hd : (period L:ℤ) ∣ n)
    (hl : -(period L:ℤ) < n) (hr : n < 4*(period L:ℤ)) :
    ∃ i : Fin 4, (i.val:ℤ)*period L = n := by
  obtain ⟨a,ha⟩ := hd
  have hp : (0:ℤ) < period L := by exact_mod_cast period_pos L
  have ha' : 0 ≤ a := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hp.le
    nlinarith
  have ha'' : a < 4 := by nlinarith
  exact ⟨⟨a.toNat,by omega⟩,by simp [ha',ha,mul_comm]⟩

theorem signed {n : ℤ} (hd : (period L:ℤ) ∣ n)
    (hl : -2*(period L:ℤ) < n) (hr : n < 2*(period L:ℤ)) :
    ∃ i : Fin 3, ((i.val:ℤ)-1)*period L = n := by
  obtain ⟨a,ha⟩ := hd
  have hp : (0:ℤ) < period L := by exact_mod_cast period_pos L
  have ha' : -2 < a := by nlinarith
  have ha'' : a < 2 := by nlinarith
  exact ⟨⟨(a+1).toNat,by omega⟩,by rw [show (((a+1).toNat:ℤ)-1) = a by omega,ha,mul_comm]⟩

theorem row_exists {k : ℤ} (hlo : (period L:ℤ) ≤ 2*k) (hhi : k ≤ period L)
    (x : Coord L) : ∃ i : Fin 4, (i.val:ℤ)*period L = row k x := by
  have h₁ := repr_bounds (curve k x)
  have h₂ := repr_bounds (curve k (x+1))
  have h₃ := repr_bounds (curve k (x+1+1))
  apply digit (row_dvd _ _)
  all_goals unfold row f; omega

theorem diag_exists (k : ℤ) (x y : Coord L) :
    ∃ i : Fin 3, ((i.val:ℤ)-1)*period L = diag k x y := by
  have h₁ := repr_bounds (curve k x)
  have h₂ := repr_bounds (y * curve k x)
  have h₃ := repr_bounds ((y+1) * curve k x)
  apply signed (diag_dvd _ _ _)
  all_goals unfold diag f U; omega

theorem neg_diag_exists (k : ℤ) (x y : Coord L) :
    ∃ i : Fin 3, ((i.val:ℤ)-1)*period L = -diag k y x := by
  obtain ⟨i,hi⟩ := diag_exists k y x
  refine ⟨⟨2-i.val,by omega⟩,?_⟩
  have he : ((2-i.val:ℕ):ℤ)-1 = -((i.val:ℤ)-1) := by omega
  rw [← hi,← neg_mul];exact congrArg (· * (period L:ℤ)) he

theorem off_exists (k : ℤ) (x y : Coord L) :
    ∃ i : Fin 3, ((i.val:ℤ)-1)*period L = off k x y := by
  have h₁ := repr_bounds (y * curve k (x+1))
  have h₂ := repr_bounds (y * curve k x)
  have h₃ := repr_bounds (x * curve k (y+1))
  have h₄ := repr_bounds (x * curve k y)
  apply signed (off_dvd _ _ _)
  all_goals unfold off U; omega

theorem realize {k : ℤ} (hlo : (period L:ℤ) ≤ 2*k) (hhi : k ≤ period L) :
    ∃ w : Labels L, ∀ x y : Coord L,
      A w (x,y)*period L = row k x ∧ B w (x,y)*period L = row k y ∧
      C w 0 (x,y)*period L = diag k x y ∧ C w 1 (x,y)*period L = off k x y ∧
      C w 2 (x,y)*period L = -diag k y x := by
  choose a ha using row_exists hlo hhi
  choose d hd using (diag_exists (L:=L) k)
  choose e he using (off_exists (L:=L) k)
  choose g hg using (neg_diag_exists (L:=L) k)
  refine ⟨⟨fun p => a p.1,fun p => a p.2,fun i p =>
    if i = 0 then d p.1 p.2 else if i = 1 then e p.1 p.2 else g p.1 p.2⟩,?_⟩
  intro x y
  exact ⟨ha _,ha _,hd _ _,he _ _,hg _ _⟩

end Cycles.Tile
