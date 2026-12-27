module

public import Cycles.Orthogonal
public import Cycles.Jordan

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Polar

open Real Matrix Spin
variable {n : ℕ} [NeZero n]

def block (s : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.of (fun i j => U j i - phase s i * U j (Spin.next i))

theorem block_anti (i j : Fin n) :
    block (-1) (anti n) i j = (cosec n (j.val-(i.val:ℝ)) -
      cosec n (j.val-(i.val:ℝ)-1)) / n := by
  simp only [block,phase,anti,of_apply,next_val]
  split
  · rename_i h
    have hn : (i.val:ℝ)+1 = n := by exact_mod_cast h
    rw [show (j.val:ℝ) - (↑(0:ℕ):ℝ) = j.val-(i.val:ℝ)-1+n by push_cast;linarith,
      cosec_add]
    ring
  rw [Nat.cast_add,Nat.cast_one,← sub_sub]
  ring

theorem block_per (i j : Fin n) :
    block 1 (periodic n) i j = (slope n (j.val-(i.val:ℝ)) -
      slope n (j.val-(i.val:ℝ)-1)) / n := by
  simp only [block,phase,periodic,of_apply,next_val,ite_self,one_mul]
  split
  · rename_i h
    have hn : (i.val:ℝ)+1 = n := by exact_mod_cast h
    rw [show (j.val:ℝ) - (↑(0:ℕ):ℝ) = j.val-(i.val:ℝ)-1+n by push_cast;linarith,
      slope_add]
    ring
  rw [Nat.cast_add,Nat.cast_one,← sub_sub]
  ring

theorem even_step {f : ℝ → ℝ} (h : ∀ r, f (-r-1) = -f r) (x y : ℝ) :
    f (x-y) - f (x-y-1) = f (y-x) - f (y-x-1) := by
  rw [show x-y-1 = -(y-x)-1 by ring,h,show y-x-1 = -(x-y)-1 by ring,h]
  ring

theorem anti_symm (n : ℕ) [NeZero n] : (block (-1) (anti n))ᵀ = block (-1) (anti n) := by
  ext i j
  rw [transpose_apply,block_anti,block_anti,even_step (cosec_odd _) (i.val:ℝ)]

theorem per_symm (n : ℕ) [NeZero n] : (block 1 (periodic n))ᵀ = block 1 (periodic n) := by
  ext i j
  rw [transpose_apply,block_per,block_per,even_step (slope_odd _) (i.val:ℝ)]

theorem anti_diag (i : Fin n) : block (-1) (anti n) i i = 2*cosec n 0 / n := by
  rw [block_anti,sub_self,show (0:ℝ)-1 = -0-1 by norm_num,cosec_odd]
  ring

theorem per_diag (i : Fin n) : block 1 (periodic n) i i = 2*slope n 0 / n := by
  rw [block_per,sub_self,show (0:ℝ)-1 = -0-1 by norm_num,slope_odd]
  ring

theorem anti_trace (n : ℕ) [NeZero n] : (block (-1) (anti n)).trace = 2 * cosec n 0 := by
  simp only [Matrix.trace,diag_apply,anti_diag,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ (count_pos n).ne']

theorem per_trace (n : ℕ) [NeZero n] : (block 1 (periodic n)).trace = 2 * slope n 0 := by
  simp only [Matrix.trace,diag_apply,per_diag,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ (count_pos n).ne']

theorem sum_step {f : ℝ → ℝ} {s : ℝ} (hf : ∀ r, f (r+n) = s * f r) (hs : |s| = 1)
    (i : Fin n) :
    (∑ j : Fin n, |f (j.val-(i.val:ℝ)) - f (j.val-(i.val:ℝ)-1)|) =
      ∑ k ∈ range n, |f (k:ℝ) - f (k-1:ℝ)| := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
  change _ = |f ((j-i).val:ℝ) - f ((j-i).val-1:ℝ)|
  rw [sub_val]
  split
  · rfl
  rw [show j.val - (i.val:ℝ) + (n:ℝ) - 1 = j.val - (i.val:ℝ) - 1 + n by ring,
    hf,hf,← mul_sub,abs_mul,hs,one_mul]

theorem sum_bound (f c : ℝ → ℝ) (h₁ : f (-1) = -f 0) (h₂ : 0 ≤ f 0)
    (h₃ : ∀ k : ℕ, k+1 < n → |f ((k:ℝ)+1) - f (k:ℝ)| ≤ c (k:ℝ) - c ((k:ℝ)+1))
    (h₄ : c (n-1:ℝ) = -c 0) :
    ∑ k ∈ range n, |f (k:ℝ) - f (k-1:ℝ)| ≤ 2*f 0 + 2*c 0 := by
  have he : (∑ k ∈ range (n-1), |f (↑(k+1:ℕ):ℝ) - f ((↑(k+1:ℕ):ℝ)-1)|)
      ≤ c 0 - c (n-1:ℝ) := by
    have ht := sum_range_sub' (fun k => c (k:ℝ)) (n-1)
    rw [Nat.cast_zero,Nat.cast_pred (NeZero.pos n)] at ht
    rw [← ht]
    refine sum_le_sum fun k hk => ?_
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact h₃ k (by have := mem_range.mp hk;omega)
  nth_rw 1 [← Nat.sub_add_cancel (NeZero.pos n : 1 ≤ n)]
  rw [sum_range_succ',Nat.cast_zero,zero_sub,h₁,sub_neg_eq_add,abs_of_nonneg (add_nonneg h₂ h₂)]
  rw [h₄] at he
  linarith

end Cycles.Polar
