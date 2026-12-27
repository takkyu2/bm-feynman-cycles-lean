module

public import Cycles.Shell

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Rank RForm Matrix
open Equiv (swap)

variable {N : ℕ} {X : Type} [Fintype X] [DecidableEq X]

structure Action (N : ℕ) (X : Type) where
  act : X → Perm N → X
  one : ∀ x, act x 1 = x
  mul : ∀ x p q, act (act x p) q = act x (p*q)

namespace Action

variable (a : Action N X)

def equ (p : Perm N) : Equiv.Perm X where
  toFun x := a.act x p
  invFun x := a.act x p⁻¹
  left_inv x := by dsimp;rw [a.mul,mul_inv_cancel,a.one]
  right_inv x := by dsimp;rw [a.mul,inv_mul_cancel,a.one]

def matrix (p : Perm N) : Matrix X X ℝ :=
  of fun x y => if a.act x p = y then 1 else 0

def link (x : X) : Matrix (Perm N) X ℝ :=
  of fun p y => if a.act x p = y then 1 else 0

def graph : Matrix X X ℝ := ∑ i : Fin N, ∑ j : Fin N, (1 - a.matrix (swap i j))

theorem mat_vec (p : Perm N) (v : X → ℝ) (x : X) :
    (a.matrix p *ᵥ v) x = v (a.act x p) := by simp [matrix,mulVec,dotProduct,ite_mul]

theorem mat_mul (p : Perm N) (H : Matrix X X ℝ) (x y : X) :
    (a.matrix p * H) x y = H (a.act x p) y := by simp [matrix,Matrix.mul_apply,ite_mul]

omit [Fintype X] [DecidableEq X] in
theorem eq_act (x y : X) (p : Perm N) : a.act x p = y ↔ x = a.act y p⁻¹ := by
  constructor
  · intro h;rw [← h,a.mul,mul_inv_cancel,a.one]
  intro h;rw [h,a.mul,inv_mul_cancel,a.one]

theorem mul_mat (p : Perm N) (H : Matrix X X ℝ) (x y : X) :
    (H * a.matrix p) x y = H x (a.act y p⁻¹) := by simp [matrix,Matrix.mul_apply,mul_ite,a.eq_act _ y p]

omit [Fintype X] in
theorem transpose (p : Perm N) : (a.matrix p)ᵀ = a.matrix p⁻¹ := by
  ext x y
  simp only [matrix,transpose_apply,of_apply,a.eq_act y x p,eq_comm (a := y) (b := a.act x p⁻¹)]

omit [Fintype X] in
theorem symm : a.graphᵀ = a.graph := by
  have ht (i j : Fin N) : (swap i j : Perm N)⁻¹ = swap i j := rfl
  simp only [graph,transpose_sum,transpose_sub,transpose_one,a.transpose,ht]

theorem intertwine (x : X) : Q N * a.link x = a.link x * a.graph := by
  simp only [Q,graph,Matrix.sum_mul,Matrix.mul_sum,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  ext p y
  have e (q : Perm N) : (shift q * a.link x) p y = (a.link x) (p*q) y := by
    simp [shift,Matrix.mul_apply,ite_mul]
  have f (H : Matrix X X ℝ) : (a.link x * H) p y = H (a.act x p) y := by
    simp [link,Matrix.mul_apply,ite_mul]
  rw [e,f];simp only [link,matrix,of_apply,a.mul]

theorem convolution (t : ℝ) (x y : X) :
    heat t a.graph x y = ∑ p : Perm N, heat t (Q N) 1 p * a.matrix p x y := by
  have h : heat t (Q N) * a.link x = a.link x * heat t a.graph :=
    Kernel.exp_intertwine (by rw [Matrix.smul_mul,Matrix.mul_smul,a.intertwine])
  have he : (a.link x * heat t a.graph) 1 y = heat t a.graph x y := by
    simp [link,Matrix.mul_apply,a.one,ite_mul]
  rw [← he,← h];rfl

theorem form (v : X → ℝ) :
    v ⬝ᵥ a.graph *ᵥ v =
      ∑ i : Fin N, ∑ j : Fin N, ∑ x, v x * (v x - v (a.act x (swap i j))) := by
  simp only [graph,sum_mulVec,sub_mulVec,one_mulVec,dotProduct_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun _ _ =>
    by rw [Pi.sub_apply,a.mat_vec]

theorem form_sq (v : X → ℝ) :
    2 * (v ⬝ᵥ a.graph *ᵥ v) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ x, (v x - v (a.act x (swap i j)))^2 := by
  rw [a.form,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hs : ∑ x, (v (a.act x (swap i j)))^2 = ∑ x, (v x)^2 :=
    Equiv.sum_comp (a.equ (swap i j)) fun x => v x ^ 2
  simp only [sub_sq,mul_sub,← sq,sum_sub_distrib,sum_add_distrib] at *
  rw [hs]
  simp only [mul_assoc,← mul_sum]
  ring

end Action

def regular (N : ℕ) : Action N (Perm N) := ⟨(· * ·),mul_one,mul_assoc⟩

theorem constant_diagonal (t : ℝ) (x : Perm N) : heat t (Q N) x x = heat t (Q N) 1 1 := by
  have hh := (regular N).convolution t x x
  change heat t (Q N) x x = _ at hh
  rw [hh]
  simp [Action.matrix,regular,mul_ite]

end Cycles.Swap
