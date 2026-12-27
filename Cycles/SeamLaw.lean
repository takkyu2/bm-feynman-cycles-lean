module

public import Cycles.Totals
public import Cycles.Window

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Rank

variable {n : ℕ} {u v : Perm n → ℝ} {c : ℝ}

theorem mean_sub (u v : Perm n → ℝ) :
    mean n (fun p => u p - v p) = mean n u - mean n v := by rw [mean,sum_sub_distrib,sub_div];rfl

theorem mean_const (n : ℕ) (c : ℝ) : mean n (fun _ => c) = c := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (order_pos n).ne'

theorem mean_mono (h : ∀ p, u p ≤ v p) : mean n u ≤ mean n v :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (order_pos _).le

theorem mean_abs (h : ∀ p, |u p| ≤ c) : |mean n u| ≤ c := by
  rw [abs_le]
  exact ⟨(mean_const n (-c)).symm.le.trans (mean_mono (fun p => (abs_le.mp (h p)).1)),
    (mean_mono (v := fun _ => c) fun p => (abs_le.mp (h p)).2).trans_eq (mean_const _ _)⟩

theorem mean_error (h : ∀ p, |u p - v p| ≤ c) :
    |mean n u - mean n v| ≤ c := by rw [← mean_sub]; exact mean_abs h

theorem mean_scale (c : ℝ) (u : Perm n → ℝ) :
    mean n (fun p => c * u p) = c * mean n u := by rw [mean,← mul_sum,mul_div_assoc];rfl

theorem cards_sum (π : Perm n) : ∑ C ∈ cycles π, (C.card:ℝ) = n := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] using
    split_sum π (fun _ => (1:ℝ))

theorem fraction_bd (π : Perm n) (u : ℝ) : |fraction π u| ≤ 1 := by
  have he : ∑ C ∈ long π u, (C.card:ℝ) ≤ n := by
    conv_rhs => rw [← cards_sum π]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  by_cases hn : n = 0
  · simp [fraction,hn]
  rw [fraction,abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity : (0:ℝ) < n)).mpr he

end Cycles.Rank

namespace Cycles.Mark

open Rank Cycles.Path

abbrev Probe := (n : ℕ) → Perm n → ℝ

def liftProbe (u : Probe) : Statistic := fun n p _ => u n p

variable {L N : ℕ} {w : Labels L} {u : Probe} {b x r : ℝ}

theorem lift_growth (hb : 0 ≤ b) (hu : ∀ n p, |u n p| ≤ b) : Growth (liftProbe u) b 0 :=
  ⟨hb,fun n p _ => by simpa only [liftProbe,pow_zero,mul_one] using hu n p⟩

theorem approx_probe (a : Bool) (h : Fits w N) (hu : ∀ n p, |u n p| ≤ b)
    (ht : tailQ L 1 ≤ 1/2) :
    |contribution w N (beta L) a (liftProbe u) - mean N (u N)| ≤ b * error L 1 := by
  unfold contribution liftProbe
  apply mean_error
  intro p
  have he := (seam_close h (1*beta L) p).trans (trace_close h one_pos ht)
  rw [one_mul] at he
  rw [obs_const,show seam w N (beta L) p * u N p - u N p =
    u N p * (seam w N (beta L) p - 1) by ring,abs_mul]
  exact mul_le_mul (hu N p) he (abs_nonneg _) ((abs_nonneg _).trans (hu N p))

def pooledProbe (L : ℕ) (r : ℝ) (u : Probe) :=
  pool L (beta L) r (fun w => mean (pop w) (u (pop w)))

theorem probe_rapid (a : Bool) (hr : 1/2 < r) (hr' : r < 2/3)
    {u : ℕ → Probe} (hb : 0 ≤ b) (hu : ∀ L n p, |u L n p| ≤ b) :
    Rapid (fun L => average L (beta L) r a (liftProbe (u L)) - pooledProbe L r (u L)) := by
  have hf (L) := lift_growth hb (u := u L) (hu L)
  have he : Rapid (fun L => average L (beta L) r a (liftProbe (u L)) -
      regular L (beta L) r a (liftProbe (u L))) := good_enough a hr hr' hf
  have hm : Rapid (fun L => regular L (beta L) r a (liftProbe (u L)) -
      pooledProbe L r (u L)) := by
    refine ((error_rapid one_pos).const_mul b).limit ?_
    filter_upwards [tail_small one_pos] with L hL
    rw [regular_eq L (beta_pos L).le r a (hf L),pooledProbe]
    exact pool_error (beta_pos L).le r (mul_nonneg hb (error_nn _ _))
      (fun w => approx_probe a (show Fits w (pop w) from rfl) (hu L) hL)
  simpa only [sub_add_sub_cancel] using he.add hm

theorem probe_limit (a : Bool) (hr : 1/2 < r) (hr' : r < 2/3)
    (hb : 0 ≤ b) (hu : ∀ n p, |u n p| ≤ b)
    (hx : Tendsto (fun n => mean n (u n)) atTop (𝓝 x)) :
    Tendsto (fun L => average L (beta L) r a (liftProbe u)) atTop (𝓝 x) := by
  have he := (probe_rapid a hr hr' (u := fun _ => u) hb (fun _ => hu)).tendsto
  simpa only [pooledProbe,sub_add_cancel,zero_add] using he.add (pool_limit hr hr' hx)

end Cycles.Mark
