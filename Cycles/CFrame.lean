module

public import Cycles.Kernel

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.CForm

open Matrix
open scoped ComplexConjugate Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
  {H U : Matrix X X ℂ} {d : X → ℝ} {u v : X → ℂ}

def n2 (u : X → ℂ) := ∑ i, ‖u i‖^2

def energy (H : Matrix X X ℂ) (u : X → ℂ) := (star u ⬝ᵥ H *ᵥ u).re

omit [DecidableEq X] in
theorem n2_dot (u : X → ℂ) : star u ⬝ᵥ u = (n2 u : ℂ) := by
  simp only [n2,Complex.ofReal_sum,dotProduct,Pi.star_apply,Complex.star_def]
  exact sum_congr rfl fun i _ => by rw [mul_comm,Complex.mul_conj,Complex.sq_norm]

omit [DecidableEq X] in
theorem n2_eq (u : X → ℂ) : n2 u = (star u ⬝ᵥ u).re := by rw [n2_dot,Complex.ofReal_re]

omit [DecidableEq X] in
theorem n2_nn (u : X → ℂ) : 0 ≤ n2 u := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq X] in
theorem adjoint (H : Matrix X X ℂ) (u v : X → ℂ) :
    star u ⬝ᵥ H *ᵥ v = star (Hᴴ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec]

theorem energy_diag (U : Matrix X X ℂ) (d : X → ℝ) (v : X → ℂ) :
    energy (U * diagonal (fun i => (d i:ℂ)) * Uᴴ) v =
      ∑ i, d i * ‖(Uᴴ *ᵥ v) i‖^2 := by
  rw [energy,← mulVec_mulVec,← mulVec_mulVec,adjoint,dotProduct,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal,Pi.star_apply,Complex.star_def,mul_comm, mul_assoc,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.sq_norm]

def Frame (H U : Matrix X X ℂ) (d : X → ℝ) :=
  Uᴴ * U = 1 ∧ H = U * diagonal (fun i => (d i:ℂ)) * Uᴴ

theorem split (h : Hᴴ = H) : ∃ U d, Frame H U d := by
  have hh : H.IsHermitian := h
  exact ⟨hh.eigenvectorUnitary,hh.eigenvalues,hh.eigenvectorUnitary.property.1,hh.spectral_theorem⟩

theorem Frame.right (h : Frame H U d) : U * Uᴴ = 1 := mul_eq_one_comm.mp h.1

theorem Frame.eigen (h : Frame H U d) (i : X) : H *ᵥ U.col i = (d i:ℂ) • U.col i := by
  have he : H * U = U * diagonal (fun i => (d i:ℂ)) := by rw [h.2,mul_assoc,h.1,mul_one]
  funext j
  change (H * U) j i = (d i:ℂ) * U j i
  rw [he,Matrix.mul_diagonal,mul_comm]

theorem Frame.unit (h : Frame H U d) (i : X) : n2 (U.col i) = 1 := by
  rw [n2_eq]
  change ((Uᴴ * U) i i).re = 1
  rw [h.1,Matrix.one_apply_eq,Complex.one_re]

theorem Frame.form (h : Frame H U d) (i : X) : energy H (U.col i) = d i := by
  rw [energy,h.eigen,dotProduct_smul,smul_eq_mul,n2_dot,h.unit,
    Complex.ofReal_one,mul_one,Complex.ofReal_re]

theorem Frame.parseval (h : Frame H U d) (v : X → ℂ) :
    ∑ i, ‖(Uᴴ *ᵥ v) i‖^2 = n2 v := by
  simpa only [one_mul,Complex.ofReal_one,diagonal_one,mul_one,h.right,energy,one_mulVec,
    n2_dot,Complex.ofReal_re] using (energy_diag U (fun _ => 1) v).symm

theorem Frame.rayleigh (h : Frame H U d) {i : X} (hi : ∀ j, d i ≤ d j) (v : X → ℂ) :
    d i * n2 v ≤ energy H v := by
  rw [h.2,energy_diag,← h.parseval,Finset.mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi _) (sq_nonneg _)

theorem Frame.simple (h : Frame H U d) {i : X} (hi : ∀ j, j ≠ i → d i < d j)
    (hv : H *ᵥ v = (d i:ℂ) • v) :
    ∃ c : ℂ, v = c • U.col i := by
  let u := Uᴴ *ᵥ v
  have he : diagonal (fun j => (d j:ℂ)) *ᵥ u = (d i:ℂ) • u := by
    have hh := congrArg (Uᴴ *ᵥ ·) hv
    rwa [h.2,mulVec_mulVec,← mul_assoc,← mul_assoc,h.1,one_mul,← mulVec_mulVec,
      mulVec_smul] at hh
  have hz (j : X) (hj : j ≠ i) : u j = 0 := by
    have hk := congrFun he j
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hk
    exact (mul_eq_zero.mp (by rw [sub_mul,hk,sub_self] : ((d j:ℂ)-d i)*u j = 0)).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hi j hj).ne'))
  refine ⟨u i,?_⟩
  have ht : v = U *ᵥ u := by unfold u;rw [mulVec_mulVec,h.right,one_mulVec]
  rw [ht]
  funext j
  rw [mulVec,dotProduct,sum_eq_single i,Pi.smul_apply,smul_eq_mul,col_apply,mul_comm]
  · intro k _ hk;rw [hz k hk,mul_zero]
  simp

end Cycles.CForm
