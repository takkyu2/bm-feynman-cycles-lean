module

public import Cycles.Action
public import Cycles.Order

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Rank RForm Matrix
open Equiv (swap)

variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {t c : ℝ}

theorem uniform_entry (hN : 2 ≤ N) (ht : 0 ≤ t) (hs : ratio N t ≤ 1/2)
    (x y : Perm N) :
    heat t (Q N) x y ≤ (1+2*ratio N t) / (N.factorial:ℝ) := by
  have he := heat_mean (Q_symm N) t x y
  rw [constant_diagonal t x,constant_diagonal t y] at he
  have hu := decay hN ht hs
  have hd : (heat t (Q N)).trace =
      (N.factorial:ℝ) * heat t (Q N) 1 1 := by
    rw [Matrix.trace]
    simp only [diag_apply,constant_diagonal t,sum_const,card_univ,nsmul_eq_mul,
      Perm,Fintype.card_perm,Fintype.card_fin]
  rw [hd] at hu
  exact (show heat t (Q N) x y ≤ heat t (Q N) 1 1 by linarith).trans
    ((le_div_iff₀' (by positivity : (0:ℝ) < N.factorial)).mpr hu)

namespace Action

variable (a : Action N X) {H : Matrix X X ℝ}

theorem exchange_trace (M : Matrix X X ℝ) (t : ℝ) :
    (M * heat t a.graph).trace =
      ∑ p : Perm N, heat t (Q N) 1 p * (a.matrix p * M).trace := by
  rw [trace_mul_comm]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,a.convolution,Finset.sum_mul,Finset.mul_sum,
    mul_assoc]
  conv_lhs => arg 2;ext;rw [sum_comm]
  rw [sum_comm]

theorem graph_commutes (hc : ∀ p : Perm N, H * a.matrix p = a.matrix p * H) :
    H * a.graph = a.graph * H := by
  simp only [graph,Finset.mul_sum,Finset.sum_mul,mul_sub,sub_mul,mul_one,one_mul,hc]

def projected (M : Matrix X X ℝ) := (∑ p : Perm N, (a.matrix p * M).trace) / (N.factorial:ℝ)

theorem compare (hN : 2 ≤ N) (ht : 0 ≤ t) (h : Hᵀ = H)
    (hn : ∀ x y, 0 ≤ heat (t/2) H x y) (hc : ∀ p, H * a.matrix p = a.matrix p * H)
    (he : ∀ v : X → ℝ, c * (v ⬝ᵥ a.graph *ᵥ v) ≤ v ⬝ᵥ H *ᵥ v)
    (hc' : 0 ≤ c) (hs : ratio N (t/2*c) ≤ 1/2) :
    (heat t H).trace ≤ (1+2*ratio N (t/2*c)) * a.projected (heat (t/2) H) := by
  have hco : H * (c • a.graph) = (c • a.graph) * H := by
    rw [Matrix.mul_smul,Matrix.smul_mul,a.graph_commutes hc]
  refine (RForm.compare h (by rw [transpose_smul,a.symm]) hco
    (fun v => by rw [smul_mulVec,dotProduct_smul,smul_eq_mul];exact he v) ht).trans ?_
  rw [RForm.heat_scale,a.exchange_trace,projected,← mul_div_assoc,← div_mul_eq_mul_div,
    Finset.mul_sum]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (uniform_entry hN (by positivity) hs 1 p) ?_
  rw [Matrix.trace]
  refine sum_nonneg fun x _ => ?_
  rw [diag_apply,a.mat_mul];exact hn _ _

end Action
end Cycles.Swap
