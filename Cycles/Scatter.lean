module

public import Cycles.Basis

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512

def scatter (w : Labels L) (N : ℕ) : Matrix (Hall w N) (Word L) ℝ :=
  of fun x η => if x.1 = η then (root (named x))⁻¹ else 0

theorem inflate (u : Word L → ℝ) (x : Hall w N) :
    (scatter w N *ᵥ u) x = u x.1 / root (named x) := by
  simp [scatter,mulVec,dotProduct,div_eq_mul_inv,mul_comm]

theorem mul_scatter (M : Matrix (Hall w N) (Hall w N) ℝ) (x : Hall w N) (η : Word L) :
    (M * scatter w N) x η =
      ∑ X : Room w N η, M x ⟨η,X⟩ / root (named (⟨η,X⟩ : Hall w N)) := by
  simp only [Matrix.mul_apply,Fintype.sum_sigma,scatter,of_apply,mul_ite,mul_zero,div_eq_mul_inv]
  rw [sum_eq_single η]
  · simp only [↓reduceIte]
  · intro ξ _ hx;simp [hx]
  simp

theorem scatter_mul (M : Matrix (Word L) (Word L) ℝ) (x : Hall w N) (η : Word L) :
    (scatter w N * M) x η = M x.1 η / root (named x) := by
  simp [Matrix.mul_apply,scatter,div_eq_mul_inv,mul_comm]

theorem driver_lift (w : Labels L) (η ξ : Word L) :
    driver L (liftSpin w η) (liftSpin w ξ) =
      (Path.shift L • (1 : Matrix (Word L) (Word L) ℝ) - spinK L) η ξ := by
  have h (b : Bit L) : Hop (liftSpin w η) (liftSpin w ξ) b ↔ flip η b = ξ :=
    ⟨fun hh => hh.2.1.symm,fun hh => hh ▸ complete_hops w η b⟩
  have hi : liftSpin w η = liftSpin w ξ ↔ η = ξ :=
    ⟨fun h => congrArg State.spin h,fun h => congrArg _ h⟩
  simp only [driver,of_apply,h,hi,show (liftSpin w η).spin = η from rfl,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,spinK]
  split <;> ring

theorem walk_scatter (w : Labels L) (N : ℕ) :
    walk w N * scatter w N = scatter w N * (Path.shift L • 1 - spinK L) := by
  ext x η
  rw [mul_scatter,scatter_mul,← driver_lift w,← sum_row x.2,sum_div]
  refine sum_congr rfl fun X _ => ?_
  rw [walk_entry,div_right_comm,mul_div_cancel_right₀ _ (root_pos _).ne']
  rfl

theorem G_scatter (w : Labels L) (N : ℕ) :
    G w N * scatter w N = scatter w N * (spinK L - spinFloor L • 1) := by
  rw [G,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,walk_scatter,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    base,sub_smul]
  abel

theorem G_vac (w : Labels L) (N : ℕ) : G w N *ᵥ vac w N = 0 := by
  have h : vac w N = scatter w N *ᵥ psi L := (funext (inflate _)).symm
  rw [h,mulVec_mulVec,G_scatter,← mulVec_mulVec,sub_mulVec,psi_eigen,smul_mulVec,one_mulVec,
    sub_self,mulVec_zero]

theorem walk_vac (w : Labels L) (N : ℕ) : walk w N *ᵥ vac w N = base L • vac w N := by
  have he := G_vac w N
  rw [G,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at he
  exact he.symm

theorem heat_scatter (w : Labels L) (N : ℕ) (t : ℝ) :
    heat t (G w N) * scatter w N =
    scatter w N * (Real.exp (t*spinFloor L) • heat t (spinK L)) := by
  have he : heat t (spinK L - spinFloor L • 1) =
      Real.exp (t*spinFloor L) • heat t (spinK L) := by
    rw [heat,smul_sub,smul_smul,neg_mul,neg_smul (t*spinFloor L),sub_neg_eq_add,Kernel.exp_shift];rfl
  rw [← he]
  exact Kernel.exp_intertwine (by rw [Matrix.smul_mul,Matrix.mul_smul,G_scatter])

theorem same_room (t : ℝ) (x : Hall w N) :
    (∑ X : Room w N x.1, heat t (G w N) x ⟨x.1,X⟩) =
      Real.exp (t * spinFloor L) * heat t (spinK L) x.1 x.1 := by
  have he := congrArg (fun M => M x x.1) (heat_scatter w N t)
  rw [mul_scatter,scatter_mul,Matrix.smul_apply,smul_eq_mul] at he
  apply (div_left_inj₀ (root_pos (named x)).ne').mp
  rw [sum_div]; exact he

end Cycles.Mark
