module

public import Cycles.Ticket

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank Matrix
variable {L N k : ℕ} {s : State L} {𝕜 : Type} [RCLike 𝕜]

theorem trail_split {M : Type} [AddCommMonoid M] (f : Trail L N (k+1) → M) :
    ∑ w, f w = ∑ j, ∑ y, ∑ w : Trail L N k, f (Fin.cons (j,y) w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv _) f,Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  rfl

def twisted (L : ℕ) (a : Bool) (φ : (Fin N → ℤ) → 𝕜) :
    Matrix (Named L N) (Named L N) 𝕜 :=
  Matrix.of fun x y => ∑ j, rate x y j • φ (jump a x j)

theorem path_power (a : Bool) {φ : (Fin N → ℤ) → 𝕜} (he : φ 0 = 1)
    (hp : ∀ u v, φ (u+v) = φ u * φ v) (k : ℕ) (x y : Named L N) :
    (∑ w : Trail L N k,
      if finish x w = y then steps x w • φ (travel a x w) else 0) =
      (twisted L a φ ^ k) x y := by
  induction k generalizing x with
  | zero => simp [finish,steps,travel,he,Matrix.one_apply]
  | succ k ih =>
    rw [trail_split,pow_succ',Matrix.mul_apply,sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← ih z,twisted,Matrix.of_apply,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [finish,steps,travel,Fin.cons_zero,Fin.tail_cons,hp]
    split
    · rw [mul_smul,smul_mul_assoc,mul_smul_comm]
    · rw [mul_zero]

theorem closed_power (x : Named L N) (π : Perm N) (k : ℕ) :
    ∑ w : Trail L N k, closed x π w = (lifted L N ^ k) x (relabel x π) := by
  have ht : twisted (N:=N) L false (fun _ => (1:ℝ)) = lifted L N := by
    ext i j; simp [twisted,lifted]
  simpa only [ht,closed,smul_eq_mul,mul_one] using
    path_power false (φ := fun _ => (1:ℝ)) rfl (by simp) k x (relabel x π)

theorem start_mass (X : Seats s N) (k : ℕ) :
    ∑ π, ∑ w : Trail L N k, closed ⟨s,X⟩ π w =
      (multiplicity s : ℝ) * (driver L ^ k) s s := by
  simp only [closed_power]
  change ∑ π, (lifted L N ^ k) ⟨s,X⟩ ⟨s,permute X π⟩ = _
  rw [sum_seam X (fun Y => (lifted L N ^ k) ⟨s,X⟩ ⟨s,Y⟩)]
  simp only [nsmul_eq_mul,← mul_sum,row_pow]

theorem projection (h : number s = N) (a : Bool) (k : ℕ) :
    slice s N a (fun _ _ _ => 1) k = (driver L ^ k) s s := by
  simp only [slice,mul_one]
  rw [sum_comm]
  simp only [start_mass,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul]
  rw [show Fintype.card (Seats s N) * multiplicity s = N.factorial from ways_mul h,
    mul_div_cancel_left₀ _ (by positivity)]

end Cycles.Path
