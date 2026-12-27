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

theorem compare_deriv {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h : ∀ x, 0 ≤ x → x ≤ s → f' x ≤ g' x)
    (hx : 0 ≤ s) : f s - f 0 ≤ g s - g 0 := by
  rcases hx.eq_or_lt with hz|hz
  · rw [hz,sub_self,sub_self]
  let z (x : ℝ) := g x - f x
  have hd (x : ℝ) : HasDerivAt z (g' x - f' x) x := (hg x).sub (hf x)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope z (fun x => g' x-f' x) hz
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hp := sub_nonneg.mpr (h c hc.1.le hc.2.le)
  rw [he,le_div_iff₀ (by linarith),zero_mul] at hp
  unfold z at hp;linarith

def mon (A : ℝ) (r : ℕ) (x : ℝ) := A*x^r/(r.factorial:ℝ)

theorem mon_succ (A : ℝ) (r : ℕ) (x : ℝ) :
    HasDerivAt (mon A (r+1)) (mon A r x) x := by
  have h := (((hasDerivAt_id' x).pow (r+1)).const_mul A).div_const ((r+1).factorial:ℝ)
  unfold mon;convert h using 1
  rw [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hr : 0 < (r.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp

theorem integrate_error {f f' : ℝ → ℝ} {ε A : ℝ} {r : ℕ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hε : 0 ≤ ε)
    (h₀ : |f 0| ≤ ε/2) (h : ∀ x, 0 ≤ x → x ≤ 1/2 → |f' x| ≤ ε + mon A r x)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    |f s| ≤ ε + mon A (r+1) s := by
  let g (x : ℝ) := ε*x + mon A (r+1) x
  have hg (x : ℝ) : HasDerivAt g (ε + mon A r x) x := by
    simpa only [mul_one,Pi.add_def,g] using! ((hasDerivAt_id' x).const_mul ε).add (mon_succ A r x)
  have hz : g 0 = 0 := by simp [g,mon]
  have hu := compare_deriv hf hg (fun x hx hx' => (abs_le.mp (h x hx (hx'.trans hs'))).2) hs
  have hl := compare_deriv (f:=fun x => -f x) (f':=fun x => -f' x)
    (fun x => (hf x).neg) hg (fun x hx hx' => neg_le.mp
      (abs_le.mp (h x hx (hx'.trans hs'))).1) hs
  rw [hz] at hl hu
  simp only [g] at hl hu
  exact abs_le.mpr (by constructor <;> linarith only [hl,hu,abs_le.mp h₀,
    mul_le_mul_of_nonneg_left hs' hε])

end Cycles.Optic
