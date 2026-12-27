module

public import Cycles.FiniteWord

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

variable {A C : Mat (Fin n)} {r b : ℕ} {w : ℝ}

def Cost (A : Mat (Fin n)) (w : ℝ) :=
  ∀ v z : Vec (Fin n), v ⬝ᵥ v = 1 → z ⬝ᵥ z = 1 → |v ⬝ᵥ A *ᵥ z| ≤ w

section
omit [NeZero n]

theorem Cost.sub {v : ℝ} (ha : Cost A w) (hc : Cost C v) : Cost (A-C) (w+v) := by
  intro x y hx hy
  rw [sub_mulVec,dotProduct_sub]
  exact (abs_sub _ _).trans (add_le_add (ha _ _ hx hy) (hc _ _ hx hy))

theorem Cost.add {v : ℝ} (ha : Cost A w) (hc : Cost C v) : Cost (A+C) (w+v) := by
  intro x y hx hy
  rw [add_mulVec,dotProduct_add]
  exact (abs_add_le _ _).trans (add_le_add (ha _ _ hx hy) (hc _ _ hx hy))

theorem Cost.unit (h : Cᵀ*C = 1) : Cost C 1 := by
  intro x y hx hy
  have hh := twice x (C *ᵥ y)
  rw [dot_orthogonal h,hx,hy] at hh
  linarith

theorem Cost.pre (ha : Cost A w) (h : Cᵀ*C = 1) : Cost (C*A) w := by
  intro x y hx hy
  rw [← mulVec_mulVec,move]
  exact ha _ _ ((dot_orthogonal (U:=Cᵀ)
    (by rw [transpose_transpose,mul_eq_one_comm.mp h]) x x).trans hx) hy

theorem Cost.post (ha : Cost A w) (h : Cᵀ*C = 1) : Cost (A*C) w := by
  intro x y hx hy
  rw [← mulVec_mulVec]
  exact ha _ _ hx ((dot_orthogonal h y y).trans hy)

theorem Cost.sum {s : Finset ℕ} {f : ℕ → Mat (Fin n)} (h : ∀ i ∈ s, Cost (f i) w) :
    Cost (-∑ i ∈ s, f i) (s.card*w) := by
  intro x y hx hy
  rw [neg_mulVec,dotProduct_neg,abs_neg,sum_mulVec,dotProduct_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => h i hi _ _ hx hy).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

end

theorem Cost.term_bound (ha : Cost A w) (i : Fin n) : Cost (bracket (term i) A) (4*w) := by
  have h₁ : (ex i)ᵀ * ex i = 1 := by rw [ex_t,ex,mask_sq]
  have h₂ : (zed i * zed (next i))ᵀ * (zed i * zed (next i)) = 1 := by
    rw [transpose_mul,zed_t,zed_t,mul_assoc,← mul_assoc (zed i),zed_sq,one_mul,zed_sq]
  rw [bracket,term,add_mul,mul_add,show 4*w = (w+w)+(w+w) by ring]
  exact ((ha.pre h₂).add (ha.pre h₁)).sub ((ha.post h₂).add (ha.post h₁))

theorem nested_cost (hl : r ≤ b) (hr : b+r < n) :
    Cost (nested (↑b:Fin n) r) (8^r * r.factorial) := by
  induction r with
  | zero =>
    rw [nested,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul]
    exact Cost.unit (by rw [zed_t,zed_sq])
  | succ r ih =>
    have ha := ih (by omega) (by omega)
    have hb := nested_support (n:=n) (r:=r) (b:=b) (by omega) (by omega)
    rw [nested,trim hb (by omega) (by omega)]
    have hc : (active b r).card = 2*(r+1) := by rw [active,Nat.card_Icc];omega
    have hd : (8:ℝ)^(r+1) * (r+1).factorial =
        (active b r).card * (4*(8^r * (r.factorial:ℝ))) := by
      rw [hc,Nat.factorial_succ,pow_succ];push_cast;ring
    rw [hd]
    exact Cost.sum fun _ _ => ha.term_bound _

end Cycles.Optic
