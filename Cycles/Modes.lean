module

public import Cycles.RealForm
public import Cycles.Statement

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

/- The real matrix identities in the next section are adapted from
takkyu2/bh-density-response-lean (Apache-2.0). -/
section RealMatrices

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sandwich_entry (U A : Matrix ι ι ℝ) (i k : ι) :
    (Uᵀ * A * U) i k = U.col i ⬝ᵥ A *ᵥ U.col k := by
  rw [Matrix.mul_assoc]
  rfl

theorem trace_spectral (U A : Matrix ι ι ℝ) (p : ι → ℝ) :
    (U * diagonal p * Uᵀ * A).trace = ∑ i, p i * (U.col i ⬝ᵥ A *ᵥ U.col i) := by
  rw [Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    sandwich_entry, mul_comm]

theorem reframe (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) (A : Matrix ι ι ℝ) :
    U * (Uᵀ * A * U) * Uᵀ = A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, one_mul, Matrix.mul_assoc, hU, mul_one]

theorem exp_spectral (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (E : ι → ℝ) (r : ℝ) :
    NormedSpace.exp (r • (U * diagonal E * Uᵀ)) =
      U * diagonal (fun i => Real.exp (r * E i)) * Uᵀ := by
  have hu : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU
  have hi : IsUnit U := ⟨⟨U, Uᵀ, mul_eq_one_comm.mp hU, hU⟩, rfl⟩
  rw [← hu, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul,
    Matrix.exp_conj _ _ hi, Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]

theorem exp_trace (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (E : ι → ℝ) (r : ℝ) :
    (NormedSpace.exp (r • (U * diagonal E * Uᵀ))).trace =
      ∑ i, Real.exp (r * E i) := by
  rw [exp_spectral U hU, trace_mul_cycle, hU, one_mul, trace_diagonal]

end RealMatrices

variable {X : Type} [Fintype X] [DecidableEq X] {H U : Matrix X X ℝ} {d : X → ℝ}

def Frame (H U : Matrix X X ℝ) (d : X → ℝ) := Uᵀ * U = 1 ∧ H = U * diagonal d * Uᵀ

theorem split (h : Hᵀ = H) : ∃ U d, Frame H U d := by
  have ha : H.IsHermitian := isHermitian_iff_isSymm.mpr h
  refine ⟨ha.eigenvectorUnitary,ha.eigenvalues,?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact ha.eigenvectorUnitary.property.1
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact ha.spectral_theorem

theorem Frame.right (h : Frame H U d) : U * Uᵀ = 1 := mul_eq_one_comm.mp h.1

theorem Frame.eigen (h : Frame H U d) (i : X) : H *ᵥ U.col i = d i • U.col i := by
  have he : H * U = U * diagonal d := by rw [h.2,mul_assoc,h.1,mul_one]
  funext j
  change (H * U) j i = d i * U j i
  rw [he,Matrix.mul_diagonal,mul_comm]

theorem Frame.unit (h : Frame H U d) (i : X) : U.col i ⬝ᵥ U.col i = 1 := by
  change (Uᵀ * U) i i = 1
  rw [h.1,Matrix.one_apply_eq]

theorem Frame.ne (h : Frame H U d) (i : X) : U.col i ≠ 0 := by
  intro hz
  have hu := h.unit i
  rw [hz,zero_dotProduct] at hu
  exact zero_ne_one hu

theorem form_diag (U : Matrix X X ℝ) (d v : X → ℝ) :
    v ⬝ᵥ (U * diagonal d * Uᵀ) *ᵥ v = ∑ i, d i * ((Uᵀ *ᵥ v) i)^2 := by
  rw [← mulVec_mulVec,← mulVec_mulVec,move,dotProduct]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

theorem Frame.parseval (h : Frame H U d) (v : X → ℝ) :
    ∑ i, ((Uᵀ *ᵥ v) i)^2 = v ⬝ᵥ v := by
  simpa only [one_mul,diagonal_one,mul_one,h.right,one_mulVec] using
    (form_diag U (fun _ => 1) v).symm

theorem rayleigh (h : Hᵀ = H) {e : ℝ}
    (hm : ∀ a : ℝ, ∀ u : X → ℝ, u ≠ 0 → H *ᵥ u = a • u → e ≤ a) (v : X → ℝ) :
    e * (v ⬝ᵥ v) ≤ v ⬝ᵥ H *ᵥ v := by
  obtain ⟨U,d,hU⟩ := split h
  rw [hU.2,form_diag,← hU.parseval,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (hm _ _ (hU.ne i) (hU.eigen i)) (sq_nonneg _)

theorem Frame.heat (h : Frame H U d) (t : ℝ) :
    Cycles.heat t H = U * diagonal (fun i => Real.exp (-t*d i)) * Uᵀ := by
  rw [Cycles.heat,h.2,exp_spectral U h.1]

theorem Frame.trace (h : Frame H U d) (t : ℝ) :
    (Cycles.heat t H).trace = ∑ i, Real.exp (-t*d i) := by
  rw [Cycles.heat,h.2,exp_trace U h.1]

theorem Frame.traces (h : Frame H U d) (A : Matrix X X ℝ) :
    ∑ i, U.col i ⬝ᵥ A *ᵥ U.col i = A.trace := by
  simpa only [one_mul,diagonal_one,mul_one,h.right] using
    (trace_spectral U A (fun _ => 1)).symm

end Cycles.RForm
