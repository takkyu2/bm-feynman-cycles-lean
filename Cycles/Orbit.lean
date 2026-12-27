module

public import Cycles.Scatter

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

def seam (w : Labels L) (N : ℕ) (t : ℝ) (p : Perm N) :=
  ∑ x, heat t (G w N) x ((rename w N).act x p)

theorem seam_pos (w : Labels L) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (p : Perm N) :
    0 ≤ seam w N t p := sum_nonneg fun _ _ => heat_nn ht _ _

theorem seam_tr (w : Labels L) (N : ℕ) (t : ℝ) (p : Perm N) :
    ((rename w N).matrix p * heat t (G w N)).trace = seam w N t p := by
  rw [Matrix.trace]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply,Swap.Action.mat_mul]
  exact congrArg (fun M => M x ((rename w N).act x p)) (heat_symm (G_symm w N) t)

theorem seam_one (w : Labels L) (N : ℕ) (t : ℝ) :
    seam w N t 1 = (heat t (G w N)).trace := rfl

theorem seam_bound (w : Labels L) (N : ℕ) (t : ℝ) (p : Perm N) :
    seam w N t p ≤ (heat t (G w N)).trace := by
  have hh := sum_le_sum (s := univ) fun x _ =>
    heat_mean (G_symm w N) t x ((rename w N).act x p)
  have he : (∑ x, heat t (G w N) ((rename w N).act x p) ((rename w N).act x p)) =
      (heat t (G w N)).trace :=
    Equiv.sum_comp ((rename w N).equ p) fun x => heat t (G w N) x x
  rw [sum_add_distrib,he,← Finset.mul_sum] at hh
  unfold seam Matrix.trace
  simp only [Matrix.trace,diag_apply] at hh ⊢
  linarith only [hh]

theorem seam_fiber (t : ℝ) (x : Hall w N) :
    ∑ p, heat t (G w N) x ((rename w N).act x p) =
      (multiplicity (liftSpin w x.1):ℝ) *
      (Real.exp (t*spinFloor L) * heat t (spinK L) x.1 x.1) := by
  rw [← same_room t x,Finset.mul_sum]
  simpa only [nsmul_eq_mul] using!
    sum_seam x.2 (fun Y => heat t (G w N) x ⟨x.1,Y⟩)

theorem seam_mean (h : Fits w N) (t : ℝ) :
    ∑ p, seam w N t p = (N.factorial:ℝ) * spinRatio L t := by
  unfold seam spinRatio spinZ
  rw [sum_comm,Fintype.sum_sigma,Matrix.trace,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun η _ => ?_
  simp only [seam_fiber,sum_const,card_univ,nsmul_eq_mul,diag_apply]
  rw [← mul_assoc]
  have he : (Fintype.card (Room w N η):ℝ) * multiplicity (liftSpin w η) =
      N.factorial := by exact_mod_cast ways_mul (size_full η h)
  rw [he]

theorem projected (h : Fits w N) (t : ℝ) :
    (rename w N).projected (heat t (G w N)) = spinRatio L t := by
  simp only [Swap.Action.projected,seam_tr,seam_mean h]
  exact mul_div_cancel_left₀ _ (by positivity)

end Cycles.Mark
