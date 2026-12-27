module

public import Cycles.Relax

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

theorem finite_cs {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

omit [DecidableEq X] in
theorem finite_vec_cs {ι : Type} (s : Finset ι) (f : ι → X → ℝ) :
    (∑ i ∈ s, f i) ⬝ᵥ (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, f i ⬝ᵥ f i := by
  simp only [dotProduct,Finset.sum_apply,← sq]
  rw [sum_comm (s:=s),mul_sum]
  exact sum_le_sum fun x _ => finite_cs s (fun i => f i x)

end Cycles.RForm

namespace Cycles.Spin
open Matrix RForm Polar
variable {n k : ℕ} [NeZero n] {u v : Vec (Fin n)} {t : ℝ} {i j : Fin n}
open scoped Fin.CommRing

def evolve (u : Vec (Fin n)) (i : Fin n) (t : ℝ) :=
  propagate (ringH n) (base n) (t/2) *ᵥ (zed i *ᵥ u)

theorem Ground.evolve_shift (hu : Ground n u) (i j : Fin n) (t : ℝ) :
    shift j *ᵥ evolve u i t = evolve u (i+j) t := by
  rw [evolve,evolve,mulVec_mulVec,← prop_commute _ _ _ (shift_h j).symm,
    ← mulVec_mulVec,hu.shifted]

theorem Ground.evolve_odd (hu : Ground n u) (i : Fin n) (t : ℝ) :
    parity (Fin n) *ᵥ evolve u i t = -evolve u i t := by
  have h : parity (Fin n) * ringH n = ringH n * parity (Fin n) := parity_comm _
  have ha : parity (Fin n) * zed i = -(zed i * parity (Fin n)) := zm_anti _ _ (mem_univ _)
  have hx : parity (Fin n) *ᵥ (zed i *ᵥ u) = -(zed i *ᵥ u) := by
    rw [mulVec_mulVec,ha,neg_mulVec,← mulVec_mulVec,hu.2.2.1]
  rw [evolve,mulVec_mulVec,← prop_commute _ _ _ h.symm,← mulVec_mulVec,hx,mulVec_neg]

theorem evolve_dot (u : Vec (Fin n)) (i j : Fin n) (t : ℝ) :
    evolve u i t ⬝ᵥ evolve u j t = correlation u i j t :=
  prop_square (ising_sym _) _ _ _ _

theorem Ground.diag (hu : Ground n u) (i : Fin n) (t : ℝ) :
    correlation u i i t = G u 0 t := by
  simpa only [G,Nat.cast_zero,zero_add] using hu.translated 0 0 i t

theorem Ground.G_nonneg (hu : Ground n u) (t : ℝ) : 0 ≤ G u 0 t := by
  rw [← hu.diag 0 t,← evolve_dot];exact sq_nn _

theorem Ground.G_le_diag (hu : Ground n u) (i j : Fin n) (t : ℝ) :
    |correlation u i j t| ≤ G u 0 t := by
  have h := twice (evolve u i t) (evolve u j t)
  rw [evolve_dot,evolve_dot,evolve_dot,hu.diag,hu.diag j] at h
  linarith only [h]

theorem Ground.G_one (hu : Ground n u) (ht : 0 ≤ t) : G u 0 t ≤ 1 := by
  rw [← hu.diag 0 t,correlation]
  exact (hu.gap.contract _ ht).trans_eq (by
    rw [move,zed_t,mulVec_mulVec,zed_sq,one_mulVec,hu.2.1])

theorem Ground.one_step (hu : Ground n u) (i : Fin n) (ht : 0 ≤ t) :
    t^2 * ((evolve u (i+2) t - evolve u i t) ⬝ᵥ (evolve u (i+2) t - evolve u i t)) ≤
      16 * G u 0 (t/2) := by
  rw [← hu.evolve_shift,← hu.diag i (t/2)]
  exact (mul_le_mul_of_nonneg_left (odd_bound (hu.evolve_odd i t)) (sq_nonneg _)).trans
    (hu.gap.relax _ ht)

end Cycles.Spin
