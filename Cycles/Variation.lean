module

public import Cycles.Box

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Box

variable {X : Type*} [AddCommGroup X] [Fintype X] {m : ℕ} {f : X → ℝ}

def tv (d : X) (f : X → ℝ) := ∑ x, |diff d f x|

theorem translate (d : X) (f : X → ℝ) : ∑ x, f (x+d) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight d) f

theorem tv_nn (d : X) (f : X → ℝ) : 0 ≤ tv d f := sum_nonneg fun _ _ => abs_nonneg _

theorem tv_add (d e : X) (f : X → ℝ) : tv (d+e) f ≤ tv d f + tv e f := by
  unfold tv
  rw [← translate d (fun x => |diff e f x|),← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold diff
  rw [← add_assoc, add_comm (|f (x+d) - f x|)]
  exact abs_sub_le (f (x+d+e)) (f (x+d)) (f x)

theorem tv_step (d : X) (f : X → ℝ) (m : ℕ) : tv (m • d) f ≤ m * tv d f := by
  induction m with
  | zero => simp [tv,diff]
  | succ m ih =>
    rw [succ_nsmul, Nat.cast_succ,add_mul,one_mul]
    exact (tv_add _ _ _).trans (add_le_add_left ih _)

theorem sum_avg (d : X) (hm : 0 < m) (f : X → ℝ) :
    (∑ x, avg d m f x) = ∑ x, f x := by
  simp only [avg, ← sum_div]
  rw [sum_comm]
  simp only [translate, sum_const,card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hm).ne'

theorem tv_avg (d e : X) (hm : 0 < m) (f : X → ℝ) :
    tv d (avg e m f) ≤ tv d f := by
  unfold tv
  rw [← avg_diff,← sum_avg e hm (fun x => |diff d f x|)]
  refine sum_le_sum fun x _ => ?_
  rw [avg,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem tv_smooth (u v d : X) (hm : 0 < m) (f : X → ℝ) :
    tv d (smooth u v m f) ≤ tv d f :=
  (tv_avg _ _ hm _).trans ((tv_avg _ _ hm _).trans
    ((tv_avg _ _ hm _).trans (tv_avg _ _ hm _)))

theorem tv_half (d e : X) (f : X → ℝ) : tv d (half e f) ≤ tv d f := by
  have he : half e f = avg e 2 f := by
    funext x
    simp [avg,half,sum_range_succ]
  rw [he]
  exact tv_avg d e (by decide) _

def localCost (h a b r : ℝ) := (a-h)*(b-h)+r^2/4
def cost (h : ℝ) (A B R : X → ℝ) := ∑ x, localCost h (A x) (B x) (R x)

omit [AddCommGroup X] [Fintype X] in
theorem one_cost {h a b r a' b' r' K : ℝ}
    (h₁ : |a-b-r| ≤ K) (h₂ : |a'-b'-r'| ≤ K) :
    localCost h ((a+a')/2) ((b+b')/2) ((r+r')/2) ≤
      (localCost h a b r + localCost h a' b' r')/2 + (K/2) * |b'-b| := by
  have he : |(a'-b'-r')-(a-b-r)| ≤ K+K :=
    (abs_sub _ _).trans (add_le_add h₂ h₁)
  have hw := mul_le_mul_of_nonneg_right he (abs_nonneg (b'-b))
  rw [← abs_mul] at hw
  unfold localCost
  linarith only [(abs_le.mp hw).1, sq_nonneg (2*(b'-b)+r'-r)]

variable {h k : ℝ} {A B R : X → ℝ}

theorem half_cost (d : X) (hk : Small k (A-B-R)) (h : ℝ) :
    cost h (half d A) (half d B) (half d R) ≤ cost h A B R + k/2 * tv d B := by
  have h₁ := sum_le_sum (s := (univ : Finset X)) fun x _ =>
    one_cost (h := h) (a := A x) (b := B x) (r := R x)
      (a' := A (x+d)) (b' := B (x+d)) (r' := R (x+d)) (hk x) (hk (x+d))
  rw [sum_add_distrib,← sum_div,sum_add_distrib,
    translate d (fun x => localCost h (A x) (B x) (R x)),← mul_sum] at h₁
  rw [← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₁
  exact h₁

omit [AddCommGroup X] in
theorem cost_symm (h : ℝ) (A B R : X → ℝ) : cost h A B R = cost h B A (-R) := by
  refine sum_congr rfl fun x _ => ?_
  simp [localCost,mul_comm]

omit [Fintype X] in
theorem half_small (hk : Small k (A-B-R)) (d : X) :
    Small k (half d A-half d B-half d R) := by
  have he : half d (A-B-R) = half d A-half d B-half d R := by
    funext x
    simp only [half, Pi.sub_apply]
    ring
  rw [← he]
  exact hk.half d

theorem half_cost' (d : X) (hk : Small k (A-B-R)) (h : ℝ) :
    cost h (half d A) (half d B) (half d R) ≤ cost h A B R + k/2 * tv d A := by
  have hp : Small k (B-A- -R) := by
    intro x
    rw [show (B-A- -R) x = -((A-B-R) x) by simp only [Pi.sub_apply,Pi.neg_apply];ring,abs_neg]
    exact hk x
  have he : half d (-R) = -half d R := by
    funext x
    simp only [half, Pi.neg_apply]
    ring
  rw [cost_symm,cost_symm h A B,← he]
  exact half_cost d hp h

theorem two_halves (d : X) (hk : Small k (A-B-R)) (h : ℝ) (hk0 : 0 ≤ k) :
    cost h (half d (half d A)) (half d (half d B)) (half d (half d R)) ≤
      cost h A B R + k * tv d B := by
  refine (half_cost d (half_small hk d) h).trans ?_
  have hv := mul_le_mul_of_nonneg_left (tv_half d d B) hk0
  linarith only [half_cost d hk h,hv]

theorem two_halves' (d : X) (hk : Small k (A-B-R)) (h : ℝ) (hk0 : 0 ≤ k) :
    cost h (half d (half d A)) (half d (half d B)) (half d (half d R)) ≤
      cost h A B R + k * tv d A := by
  refine (half_cost' d (half_small hk d) h).trans ?_
  have hv := mul_le_mul_of_nonneg_left (tv_half d d A) hk0
  linarith only [half_cost' d hk h,hv]

end Cycles.Box
