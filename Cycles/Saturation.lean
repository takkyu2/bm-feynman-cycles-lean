module

public import Cycles.Tile

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Tile

variable {L : ℕ} {k : ℤ} {w : Labels L}

def Matches (k : ℤ) (w : Labels L) : Prop := ∀ x y : Coord L,
    A w (x,y)*period L = row k x ∧ B w (x,y)*period L = row k y ∧
    C w 0 (x,y)*period L = diag k x y ∧ C w 1 (x,y)*period L = off k x y ∧
    C w 2 (x,y)*period L = -diag k y x

theorem per_ne (L : ℕ) : (period L : ℤ) ≠ 0 :=
  (Int.natCast_pos.mpr (period_pos L)).ne'

theorem Matches.regular (hm : Matches k w) (p : Site L) :
    diffZ true (A w) p = 0 ∧ diffZ false (B w) p = 0 ∧ residue w p = 0 := by
  rcases p with ⟨x,y⟩
  have ha := fun i j => (hm i j).1
  have hb := fun i j => (hm i j).2.1
  have hc := fun i j => (hm i j).2.2.1
  have hd := fun i j => (hm i j).2.2.2.1
  have he := fun i j => (hm i j).2.2.2.2
  refine ⟨?_,?_,?_⟩
  all_goals
    apply mul_right_cancel₀ (per_ne L)
    simp only [diffZ, residue, axis, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk, add_zero,
      zero_mul, sub_mul, add_mul, ha, hb, hc, hd, he]
  · ring
  · ring
  unfold row diag off
  ring

theorem sum_row (L : ℕ) (k : ℤ) :
    (∑ x : Coord L, row k x) = (period L:ℤ) * (2*k) := by
  have he : ∑ x : Coord L, (f k (x+1+1) - f k (x+1)) =
      ∑ x : Coord L, (f k (x+1) - f k x) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun x : Coord L => f k (x+1) - f k x)
  simp only [row, sum_add_distrib, sum_const, card_univ, Coord, ZMod.card, nsmul_eq_mul]
  rw [sum_sub_distrib, he,sub_self,add_zero]
  rfl

theorem Matches.moments (hm : Matches k w) :
    (∑ p, A w p) = (period L:ℤ)*(2*k) ∧
    (∑ p, B w p) = (period L:ℤ)*(2*k) ∧
    (∑ p, A w p*B w p) = (2*k)^2 := by
  have ha := fun i j => (hm i j).1
  have hb := fun i j => (hm i j).2.1
  have hc : Fintype.card (Coord L) = period L := ZMod.card _
  refine ⟨?_,?_,?_⟩
  · apply mul_right_cancel₀ (per_ne L)
    simp only [Fintype.sum_prod_type, sum_mul, ha,sum_const,card_univ,hc,nsmul_eq_mul,
      ← mul_sum, sum_row]
    ring
  · apply mul_right_cancel₀ (per_ne L)
    simp only [Fintype.sum_prod_type, sum_mul, hb,sum_const,card_univ,hc,nsmul_eq_mul, sum_row]
    ring
  · apply mul_right_cancel₀ (pow_ne_zero 2 (per_ne L))
    have he (x y : Coord L) :
        A w (x,y)*B w (x,y)*(period L:ℤ)^2 = row k x * row k y := by
      rw [← ha x y, ← hb x y];ring
    rw [Fintype.sum_prod_type,sum_mul]
    simp_rw [sum_mul, he,← mul_sum,sum_row,← sum_mul,sum_row]
    ring

def slope (L : ℕ) (k : ℤ) : ℝ := 2*k/(period L:ℝ)

theorem Matches.value (hm : Matches k w) (s : State L) (hw : s.label = w)
    (hQ : charge s = fill w) (r : ℝ) :
    penalty s = 0 ∧ bare s r = (2*(k:ℝ))^2 -
      r*(4*volume L + 2*period L*(2*k:ℝ)+(2*(k:ℝ))^2) := by
  have hz : penalty s = 0 := by
    refine sum_eq_zero fun x _ => ?_
    obtain ⟨ha,hb,hc⟩ := hm.regular x
    simp [penaltyAt,mismatch,hw,hQ,ha,hb,hc]
  have hn : (number s:ℤ) = 4*(volume L:ℤ) + 2*(period L:ℤ)*(2*k) + (2*k)^2 := by
    rw [number_charge,hQ]
    simp only [fill,sum_add_distrib,sum_const,card_univ,card_site,nsmul_eq_mul,hm.moments.1,
      hm.moments.2.1,hm.moments.2.2]
    ring
  refine ⟨hz,?_⟩
  rw [bare,hz,hw]
  have ha : (∑ p, (A w p:ℝ) * B w p) = (2*(k:ℝ))^2 := by exact_mod_cast hm.moments.2.2
  have hb : (number s:ℝ) = 4*volume L + 2*period L*(2*k:ℝ)+(2*(k:ℝ))^2 := by exact_mod_cast hn
  rw [ha,hb];simp

theorem approx {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (L : ℕ) :
    ∃ k : ℤ, ((period L:ℤ) ≤ 2*k ∧ k ≤ period L) ∧
      (2*(k:ℝ))^2 - r*(4*volume L + 2*period L*(2*k:ℝ)+(2*(k:ℝ))^2)
        ≤ volume L * bottom r + 1 := by
  have h₀ : 0 < 1-r := by linarith
  have h₁ : 1 < optimum r := (lt_div_iff₀ h₀).mpr (by linarith)
  have h₂ : optimum r < 2 := (div_lt_iff₀ h₀).mpr (by linarith)
  have hp : (0:ℝ) < period L := Nat.cast_pos.mpr (period_pos L)
  let k := round (optimum r * period L / 2)
  have hround : |optimum r * period L / 2 - (k:ℝ)| ≤ 1/2 := abs_sub_round _
  obtain ⟨hx,hy⟩ := abs_le.mp hround
  have hlo : (period L:ℝ) < 2*(k:ℝ)+1 := by
    linarith [mul_lt_mul_of_pos_right h₁ hp]
  have hhi : 2*(k:ℝ) < 2*(period L:ℝ)+1 := by
    linarith [mul_lt_mul_of_pos_right h₂ hp]
  have ho : (period L:ℤ) < 2*k+1 := by exact_mod_cast hlo
  have hh : 2*k < 2*(period L:ℤ)+1 := by exact_mod_cast hhi
  refine ⟨k,⟨by omega, by omega⟩,?_⟩
  have ha : ((2:ℝ)*k - optimum r * period L)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have he : (2*(k:ℝ))^2 - r*(4*volume L + 2*period L*(2*k:ℝ)+(2*(k:ℝ))^2) =
      volume L * bottom r + (1-r)*(2*(k:ℝ) - optimum r * period L)^2 := by
    simp only [volume,Nat.cast_pow,bottom,optimum]
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left ha h₀.le,hr]

end Cycles.Tile
