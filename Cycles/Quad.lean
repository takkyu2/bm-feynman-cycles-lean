module

public import Cycles.Decay

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

abbrev Quad (n : ℕ) := Fin 4 → Space (Fin n)

def transition (d : Vec (Fin n)) (x : Quad n) := ∑ a, (d (x a) - base n)
def amplitude (u : Vec (Fin n)) (U : Mat (Fin n)) (i : Fin n) (x : Quad n) :=
  ∏ a, (zed i *ᵥ u) ⬝ᵥ U.col (x a)

def strength (u : Vec (Fin n)) (U : Mat (Fin n)) (c : Fin n → ℝ) (x : Quad n) :=
  (∑ i, c i * amplitude u U i x)^2

def weight (u : Vec (Fin n)) (U : Mat (Fin n)) (x : Quad n) :=
  strength u U (fun _ => 1) x / (2*n)

def quadSum (u : Vec (Fin n)) (U : Mat (Fin n)) (d : Vec (Fin n)) (f : ℝ → ℝ) :=
  ∑ x, weight u U x * f (transition d x)

omit [NeZero n] in
theorem weight_nonneg (u : Vec (Fin n)) (U : Mat (Fin n)) (x : Quad n) :
    0 ≤ weight u U x := by unfold weight strength;positivity

theorem transition_nonneg (hu : Ground n u) (hf : Frame (ringH n) U d) (x : Quad n) :
    0 ≤ transition d x := sum_nonneg fun a _ => sub_nonneg.mpr (hu.gap.lower hf (x a))

theorem quad_corr (hf : Frame (ringH n) U d) (u : Vec (Fin n)) (i j : Fin n) (t : ℝ) :
    correlation u i j t ^ 4 =
    ∑ x, amplitude u U i x * amplitude u U j x * exp (-t * transition d x) := by
  have h : correlation u i j t ^ 4 =
      ∏ _ : Fin 4, (zed i *ᵥ u) ⬝ᵥ propagate (ringH n) (base n) t *ᵥ (zed j *ᵥ u) := by
    rw [prod_const,card_univ,Fintype.card_fin];rfl
  simp only [h,hf.corr]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [amplitude,amplitude,transition,mul_sum,Real.exp_sum,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun a _ => by ring

theorem quad_gram (hf : Frame (ringH n) U d) (u : Vec (Fin n)) (c : Fin n → ℝ) (t : ℝ) :
    (∑ i, ∑ j, c i * c j * correlation u i j t ^ 4) =
      ∑ x, strength u U c x * exp (-t * transition d x) := by
  have h (x : Quad n) : strength u U c x =
      ∑ i, ∑ j, c i * amplitude u U i x * (c j * amplitude u U j x) := by
    rw [strength,sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [quad_corr hf,h,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

theorem quad_monotone (hu : Ground n u) (c : Fin n → ℝ) (ht : 0 ≤ t) :
    0 ≤ (∑ i, ∑ j, c i * c j * correlation u i j t ^ 4) ∧
    (∑ i, ∑ j, c i * c j * correlation u i j t ^ 4) ≤
      (∑ i, ∑ j, c i * c j * correlation u i j 0 ^ 4) := by
  obtain ⟨U,d,hf⟩ := RForm.split hu.gap.1
  rw [quad_gram hf,quad_gram hf u c 0]
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
  rw [neg_zero,zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (transition_nonneg hu hf x)

end Cycles.Optic
