module

public import Cycles.SeamLaw

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Rank

theorem thermal_fraction {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Tendsto (fun L => Path.average L (beta L) r a (fun _ p _ => fraction p u))
      atTop (𝓝 (1-u)) := by
  exact Mark.probe_limit a hr hr' (u := fun _ p => fraction p u) zero_le_one
    (fun _ p => fraction_bd p u) (mean_fraction_limit hu hu')

theorem quarter (a : Bool) :
    ∀ᶠ L in atTop, 1/2 ≤ Path.average L (beta L) mu a (fun _ p _ => fraction p (1/4)) := by
  exact (thermal_fraction (r := mu) (by norm_num [mu]) (by norm_num [mu]) a
    (u := 1/4) (by norm_num) (by norm_num)).eventually_const_le (by norm_num)

theorem thermal_ranks {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    (f : BoundedContinuousFunction Masses ℝ) :
    Tendsto (fun L => Path.average L (beta L) r a
      (fun n p _ => f (fractions n (profile p)))) atTop (𝓝 (PDmean f)) := by
  refine Mark.probe_limit a hr hr' (u := fun n p => f (fractions n (profile p)))
    (norm_nonneg f) (fun _ _ => ?_) ?_
  · rw [← Real.norm_eq_abs];exact f.norm_coe_le_norm _
  simpa only [mean,order_eq] using uniform_ranks f

theorem seam_mixing {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool)
    (f : (L n : ℕ) → Perm n → ℝ) (hf : ∀ L n p, |f L n p| ≤ 1) (m : ℕ) :
    Tendsto (fun L => (period L:ℝ)^m *
      (Path.average L (beta L) r a (fun n p _ => f L n p) -
       Path.average L (beta L) r a (fun n _ _ => (∑ p, f L n p) / n.factorial)))
      atTop (𝓝 0) := by
  let g : ℕ → Mark.Probe := fun L n _ => mean n (f L n)
  have hg (L n : ℕ) (_ : Perm n) : |mean n (f L n)| ≤ 1 := mean_abs (hf L n)
  have h := (Mark.probe_rapid a hr hr' zero_le_one hf m).sub
    (Mark.probe_rapid (u := g) a hr hr' zero_le_one hg m)
  have he (L : ℕ) : Mark.pooledProbe L r (g L) = Mark.pooledProbe L r (f L) := by
    simp only [Mark.pooledProbe,g,mean_const]
  simp only [he,← mul_sub,sub_sub_sub_cancel_right,sub_zero] at h
  simpa only [Mark.liftProbe,g,mean,order_eq] using! h

end Cycles
