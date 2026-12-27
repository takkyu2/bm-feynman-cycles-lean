module

public import Cycles.Stagger

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

theorem even_odd_sum (f : ℕ → ℝ) (r : ℕ) :
    ∑ k ∈ range (2*r), f k = ∑ j ∈ range r, (f (2*j)+f (2*j+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

theorem pairs_sign (f : ℕ → ℝ) (r : ℕ) :
    ∑ k ∈ range (2*r), (-1:ℝ)^k * f k = ∑ j ∈ range r, (f (2*j)-f (2*j+1)) := by
  rw [even_odd_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,one_mul,neg_one_mul,sub_eq_add_neg]

theorem reverse_corr (hu : Ground n u) (hk : k ≤ n) (t : ℝ) :
    G u (n-k) t = G u k t := by
  rw [G,G,Nat.cast_sub hk,show (↑n:Fin n) = 0 by ext;simp,zero_sub]
  have h := hu.translated 0 (-(↑k:Fin n)) k t
  rw [zero_add,neg_add_cancel,sym_corr _ (↑k:Fin n)] at h
  exact h.symm

theorem alt_initial (hu : Ground n u) (hm : 0 < m) (hn : n = 4*m) :
    alternating u 0 ≤ 1 := by
  let f (i : ℕ) := G u i 0 ^ 4
  have hc (k : ℕ) (hk : k < 2*m) : f (k+1) ≤ f k := by
    simp only [f,hu.initial (by omega : k+1 < n),hu.initial (by omega : k < n)]
    exact pow_le_pow_left₀ (spatial_pos (by omega : k+1 ≤ n)).le
      (spatial_mono (m:=2*m-1) (by omega) (by omega) (by omega)) _
  have ha : ∑ j ∈ range m, (f (2*j) - f (2*j+1)) ≤ 1 := by
    have h : ∑ j ∈ range m, (f (2*j) - f (2*j+1)) ≤
        ∑ j ∈ range m, (f (2*j) - f (2*(j+1))) := by
      refine sum_le_sum fun j h => ?_
      rw [Nat.mul_succ]
      exact sub_le_sub_left (hc (2*j+1) (by have := mem_range.mp h; omega)) _
    have h₁ : f 0 ≤ 1 := by
      unfold f;simpa using pow_le_pow_left₀ (hu.G_nonneg 0) (hu.G_one le_rfl) 4
    have hh := sum_range_sub (fun j => f (2*j)) m
    rw [mul_zero,sum_sub_distrib] at hh
    simp only [sum_sub_distrib] at h ⊢
    linarith only [h,hh,h₁,show 0 ≤ f (2*m) from by unfold f;positivity]
  have hb : ∑ j ∈ range m, (f (2*(m+j)) - f (2*(m+j)+1)) ≤ 0 := by
    refine sum_nonpos fun j hj => sub_nonpos.mpr ?_
    have hl := mem_range.mp hj
    have he (l : ℕ) (h : l ≤ n) : f l = f (n-l) := by unfold f;rw [reverse_corr hu h]
    rw [he (2*(m+j)) (by omega),he (2*(m+j)+1) (by omega),
      show n-2*(m+j) = n-(2*(m+j)+1)+1 by omega]
    exact hc _ (by omega)
  unfold alternating
  rw [show range n = range (2*(2*m)) by congr 1;omega,pairs_sign,two_mul,sum_range_add]
  exact (add_le_add ha hb).trans_eq (add_zero _)

theorem fold_defect (hu : Ground n u) (hn : n = 4*m) (t : ℝ) :
    (∑ j ∈ range (2*m), defect u t (2*j+1)) = 2 * ∑ j ∈ range m, defect u t (2*j+1) := by
  rw [two_mul,sum_range_add,two_mul]
  apply congrArg ((∑ j ∈ range m, defect u t (2*j+1)) + ·)
  conv_rhs => rw [← sum_range_reflect _ m]
  refine sum_congr rfl fun j hj => ?_
  have hl := mem_range.mp hj
  rw [show 2*(m-1-j)+1 = n-(2*(m+j)+1) by omega]
  unfold defect
  rw [reverse_corr hu (by omega : 2*(m+j)+1 ≤ n),reverse_corr hu (by omega : 2*(m+j)+1 ≤ n)]

def oddPart (u : Vec (Fin n)) (t : ℝ) (m : ℕ) :=
  2 * ∑ j ∈ range m, defect u t (2*j+1)

theorem alternate_remainder (hu : Ground n u) (hm : 0 < m) (hn : n = 4*m) (ht : 0 ≤ t) :
    oddPart u t m ≤ growth u t ∧ growth u t ≤ oddPart u t m + 1/2 := by
  have h := alternating_bounds hu hn ht
  have h₀ := alt_initial hu hm hn
  have hh : alternating u 0 - alternating u t =
      ∑ k ∈ range n, (-1:ℝ)^k * defect u t k := by
    simp only [alternating,defect,mul_sub,sum_sub_distrib]
  have he : growth u t = oddPart u t m + (alternating u 0 - alternating u t)/2 := by
    rw [growth,oddPart,← fold_defect hu hn,hh,show range n = range (2*(2*m)) by congr 1;omega,
      pairs_sign,even_odd_sum,sum_sub_distrib,sum_add_distrib]
    ring
  rw [he];constructor <;> linarith

end Cycles.Optic
