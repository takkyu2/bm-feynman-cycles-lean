module

public import Cycles.Contact

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

theorem profile_neg (ν x : ℝ) : profile ν (-x) = -profile ν x := by
  rw [profile,profile,neg_sq,neg_mul]

theorem pair_reorder {X : Type} [Fintype X] (f g : X → X → ℝ)
    (h : ∀ i j, f i j + f j i = g i j + g j i) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j := by
  have he := sum_congr (s₁:=univ) rfl fun i _ => sum_congr (s₁:=univ) rfl fun j _ => h i j
  simp only [sum_add_distrib,swap_double (F:=f),swap_double (F:=g)] at he
  linarith only [he]

theorem value_eq (p : Basis L) (t r : ℝ) (a : Bool) (ν : ℝ) :
    value p t r a (profile ν) = lehmann p t r a ν := by
  rw [value,lehmann,Nat.cast_ofNat]
  congr 1
  simp only [Finset.mul_sum]
  apply pair_reorder
  intro i j
  rw [dipole_pair p a j i,show profile ν (p.2 i - p.2 j) = -profile ν (p.2 j-p.2 i) by
    rw [← profile_neg,neg_sub]]
  rcases lt_trichotomy (p.2 i) (p.2 j) with h|h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt,profile];ring
  · rw [h,sub_self,profile];simp
  rw [ite_eq_right h.not_gt,ite_eq_left h,profile,sub_sq_comm (p.2 i)];ring

theorem positive (p : Basis L) (ht : 0 ≤ t) (r : ℝ) (a : Bool) (ν : ℝ) :
    0 ≤ lehmann p t r a ν := by
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
  split
  · rename_i h
    have he : gibbs L t r (p.2 j) ≤ gibbs L t r (p.2 i) :=
      div_le_div_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr ht))) (Z_pos _ _ ht).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h.le))
      (sq_nonneg _)) (by positivity)
  exact le_rfl

end Cycles.Probe
