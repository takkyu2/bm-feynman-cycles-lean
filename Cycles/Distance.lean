module

public import Cycles.Seats
public import Cycles.Swap
public import Cycles.Lower

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.SpaceMix

open Rank Cycles.Path
open Equiv (swap)

variable {L N : ℕ} {s : State L}

/-- A squared transposition distance, averaged over all arrangements of names. -/
def cost (f : Perm N → ℝ) (i j : Fin N) :=
  ∑ p : Perm N, (f p - f (swap i j * p))^2

variable (f : Perm N → ℝ)

theorem cost_nn (i j : Fin N) : 0 ≤ cost f i j := sum_nonneg fun _ _ => sq_nonneg _

theorem cost_reindex (i j : Fin N) (q : Perm N) :
    ∑ p, (f (q*p) - f (swap i j * (q*p)))^2 = cost f i j :=
  Equiv.sum_comp (Equiv.mulLeft q) fun p => (f p - f (swap i j * p))^2

theorem young3 (a b c d t : ℝ) (ht : 0 ≤ t) :
    t*(a-d)^2 ≤ (t+1)*(b-c)^2 + (2*(t+1)*t)*((a-b)^2+(c-d)^2) := by
  have h₁ := sq_nonneg (t*(a-b+c-d) - (b-c))
  have h₂ := mul_nonneg (mul_nonneg (show 0 ≤ t+1 by linarith) ht) (sq_nonneg (a-b-(c-d)))
  linarith only [h₁,h₂]

theorem triangle (i j k : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    t*cost f i k ≤ (t+1)*cost f i j + 4*(t+1)*t*cost f j k := by
  by_cases he : i = j
  · rw [he]
    have hn := cost_nn f j k
    have h₀ := cost_nn f j j
    nlinarith [mul_nonneg (sq_nonneg t) hn,mul_nonneg ht hn,mul_nonneg ht h₀]
  by_cases he' : i = k
  · rw [he']
    have hk : cost f k k = 0 := by
      rw [cost,show swap k k = (1 : Perm N) from Equiv.swap_self k];simp
    rw [hk,mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (cost_nn f k j))
      (mul_nonneg (by positivity) (cost_nn f j k))
  let p : Perm N := swap j k
  let q : Perm N := swap i j * p
  have h : p*q = swap i k := by
    dsimp [q,p]
    rw [← mul_assoc,Swap.commute_swap (swap j k) i j,Equiv.swap_apply_of_ne_of_ne he he',
      Equiv.swap_apply_left,mul_assoc,Swap.cancel_swap,mul_one]
  have ht' (x : Perm N) :
      t*(f x - f (swap i k * x))^2 ≤ (t+1)*(f (p*x)-f (swap i j * (p*x)))^2 +
      (2*(t+1)*t)*((f x-f (p*x))^2+(f (q*x)-f (p*(q*x)))^2) := by
    rw [← h,mul_assoc p,← mul_assoc (swap i j)]
    exact young3 _ _ _ _ _ ht
  have hs := sum_le_sum (s := univ) (fun x _ => ht' x)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,cost_reindex f i j,
    show p = swap j k from rfl,cost_reindex f j k q] at hs
  change t*cost f i k ≤ _ + _*(cost f j k + cost f j k) at hs
  linarith only [hs]

theorem same (X : Seats s N) (v : Seats s N → ℝ) {i j : Fin N} (h : X.val i = X.val j) :
    cost (fun p => v (permute X p)) i j = 0 := by
  refine sum_eq_zero fun p _ => ?_
  have he : permute X (swap i j * p) = permute X p := by
    refine Subtype.ext (funext fun k => ?_)
    change X.val (swap i j (p k)) = X.val (p k)
    rw [Equiv.swap_apply_def];split_ifs with h₁ h₂
    · rw [h₁,h]
    · rw [h₂,h]
    rfl
  simp [he]

theorem replace_one (X : Seats s N) (v : Seats s N → ℝ) {i j k : Fin N}
    (hh : X.val j = X.val k) :
    cost (fun p => v (permute X p)) i k ≤ 2 * cost (fun p => v (permute X p)) i j := by
  have ht := triangle (fun p => v (permute X p)) i j k 1 zero_le_one
  rw [same X v hh] at ht
  linarith

theorem replace_both (X : Seats s N) (v : Seats s N → ℝ) {i j k l : Fin N}
    (ha : X.val k = X.val i) (hb : X.val l = X.val j) :
    cost (fun p => v (permute X p)) i j ≤ 4 * cost (fun p => v (permute X p)) k l := by
  have h₁ := replace_one (i := i) X v hb
  have h₂ := replace_one (i := l) X v ha
  have hs (i j : Fin N) : cost (fun p => v (permute X p)) i j =
      cost (fun p => v (permute X p)) j i := by rw [cost,cost,Equiv.swap_comm]
  rw [hs l i,hs l k] at h₂
  linarith

end Cycles.SpaceMix
