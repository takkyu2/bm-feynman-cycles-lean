module

public import Cycles.Count

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Equiv (swap)
open Rank RForm

variable {N : ℕ} {f : Fn N} {S D : Names N} {i j : Fin N} {W : Submodule ℝ (Fn N)}

open Matrix
variable {d : Fn N} {U : Matrix (Perm N) (Perm N) ℝ} {k : ℕ} {t : ℝ}

def chunk (d : Fn N) (k : ℕ) : Finset (Perm N) := if k < N then low d k else univ

theorem size (hu : Frame (Q N) U d) (hN : 2 ≤ N) (hk : k ≤ N) :
    (chunk d k).card ≤ (N^2)^k := by
  rcases hk.eq_or_lt with e|e
  · subst k
    simp only [chunk,lt_self_iff_false,↓reduceIte,card_univ,Perm,Fintype.card_perm,Fintype.card_fin]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by nlinarith) _)
  rw [chunk,ite_eq_left e];exact low_card hu hN e

theorem cover (hu : Frame (Q N) U d) (x : Perm N) :
    ∃ k ∈ range (N+1), x ∈ chunk d k ∧ (N:ℝ)*k/8 ≤ d x := by
  let s := (range (N+1)).filter (fun k : ℕ => (N:ℝ)*k/8 ≤ d x)
  have hn : s.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,by simpa using Q_nn hu x⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image s id hn
  obtain ⟨hr,hq⟩ := mem_filter.mp hk
  refine ⟨k,hr,?_,hq⟩
  unfold chunk
  split_ifs with h
  · apply mem_filter.mpr
    refine ⟨mem_univ _,le_of_not_ge fun hl => ?_⟩
    have ht : k+1 ≤ k := hm (k+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),by
      simpa only [Nat.cast_add,Nat.cast_one] using hl⟩)
    omega
  exact mem_univ _

def ratio (N : ℕ) (t : ℝ) : ℝ := (N:ℝ)^2 * Real.exp (-t*N/8)

theorem geom (q : ℝ) (hq : 0 ≤ q) (hle : q ≤ 1/2) (n : ℕ) :
    ∑ k ∈ range n, q^k ≤ 1+2*q := by
  induction n with
  | zero => simp;linarith
  | succ n ih =>
    rw [sum_range_succ',pow_zero]
    simp only [pow_succ,← sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right ih hq]

theorem decay (hN : 2 ≤ N) (ht : 0 ≤ t) (hs : ratio N t ≤ 1/2) :
    (heat t (Q N)).trace ≤ 1+2*ratio N t := by
  obtain ⟨U,d,hu⟩ := RForm.split (Q_symm N)
  rw [hu.trace]
  let r := Real.exp (-t*N/8)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have ha (x : Perm N) :
      Real.exp (-t*d x) ≤ ∑ k ∈ range (N+1), if x ∈ chunk d k then r^k else 0 := by
    obtain ⟨k,hk,he,hv⟩ := cover hu x
    refine le_trans ?_ (single_le_sum (f := fun i => if x ∈ chunk d i then r^i else 0)
      (fun _ _ => by split <;> positivity) hk)
    rw [ite_eq_left he,show r = Real.exp (-t*N/8) from rfl,← Real.exp_nat_mul,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr ht)]
  refine (sum_le_sum (s := univ) (fun x _ => ha x)).trans ?_
  rw [sum_comm]
  apply le_trans _ (geom _ (by unfold ratio;positivity) hs (N+1))
  refine sum_le_sum fun k hk => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,ratio,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size hu hN (Nat.le_of_lt_succ
    (mem_range.mp hk))) (pow_nonneg hr _)

end Cycles.Swap
