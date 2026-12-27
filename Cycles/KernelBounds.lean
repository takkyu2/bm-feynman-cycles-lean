module

public import Cycles.Peak

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {r j' : ℕ}

theorem growth_small (hu : Ground n u) (hn : n = 4*m) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (h₁ : t ≤ 1) : growth u (2*t) - growth u t ≤ incBound := by
  have h₂ := (approximation hu hn (le_refl 1) hm
    (by norm_num : ((1:ℕ):ℝ) ≤ 2) (by norm_num)).2
  have ha := (spatial_four (m:=2*m-1) (by omega) (by omega : n = _) (by omega : 1 ≤ _)).2
  have hz := growth_mono hu ht
  rw [growth_zero] at hz
  have h₀ := growth_mono hu (show 2*t ≤ 2 by linarith)
  simp only [lead,range_one,sum_singleton,mul_zero,zero_add] at h₂
  rw [Nat.cast_one] at ha
  have he : 0 ≤ errBound := by unfold errBound decayConstant;positivity
  unfold incBound
  linarith only [ha,h₂,hz,h₀,he,exp_pos 1]

theorem kernel_low (hu : Ground n u) (hf : Frame (ringH n) U d) (ht : 0 ≤ t) (b : ℝ) :
    growth u (b*t) - growth u t ≤ (b+1) * kernel u U d t := by
  rw [growth_inc hu hf,kernel,quadSum,quadSum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [neg_mul,neg_mul,mul_assoc b,mul_left_comm (b+1)]
  exact mul_le_mul_of_nonneg_left (peak_lower _ _ (mul_nonneg ht (transition_nonneg hu hf x)))
    (weight_nonneg _ _ _)

theorem kernel_step (hu : Ground n u) (hf : Frame (ringH n) U d) (ht : 0 ≤ t) :
    kernel u U d t ≤ exp 6 * (growth u (2*t) - growth u t) + 3/4 * kernel u U d (t/2) := by
  rw [growth_inc hu hf,kernel,kernel,quadSum,quadSum,quadSum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [neg_mul,neg_mul,mul_assoc (2:ℝ),show t/2 * transition d x = t*transition d x/2 by ring,mul_left_comm (exp _),
    mul_left_comm (3/4:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (peak_upper _ (mul_nonneg ht (transition_nonneg hu hf x)))
    (weight_nonneg _ _ _)

def upper := 4 * exp 6 * incBound

theorem kernel_upper (hu : Ground n u) (hf : Frame (ringH n) U d) (hn : n = 4*m)
    (ht : 0 ≤ t) (hm : 2*t ≤ m) : kernel u U d t ≤ upper := by
  have hc : Continuous (kernel u U d) := by
    unfold kernel quadSum peak
    fun_prop (disch := intro;positivity)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) hc.continuousOn
  have h₁ : 1 ≤ m := by have := NeZero.pos n;omega
  have h₂ : growth u (2*s) - growth u s ≤ incBound := by
    rcases le_total s 1 with h|h
    · exact growth_small hu hn h₁ hs.1 h
    exact growth_upper hu hn h (by linarith only [hs.2,hm])
  refine le_trans (hmax (Set.right_mem_Icc.mpr ht)) ?_
  have h₃ := hmax (show s/2 ∈ Set.Icc (0:ℝ) t from ⟨by linarith [hs.1],by linarith [hs.1,hs.2]⟩)
  change kernel u U d (s/2) ≤ kernel u U d s at h₃
  unfold upper
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (exp_pos 6).le,kernel_step hu hf hs.1]

theorem positive_window : ∃ b c : ℝ, 2 ≤ b ∧ 0 < c ∧
    ∀ {n m : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)} {t : ℝ},
      Ground n u → Frame (ringH n) U d → n = 4*m → 1 ≤ t → b*t ≤ m →
      c ≤ kernel u U d t ∧ kernel u U d t ≤ upper := by
  obtain ⟨b,hb,h⟩ := factor_exists
  have hp : 0 < b+1 := by linarith
  refine ⟨b+1,1/(b+1),by linarith,by positivity,?_⟩
  intro n m _ u d U t hu hf hn ht hm
  have ht' : 0 ≤ t := by linarith
  refine ⟨(div_le_iff₀' hp).mpr ((h hu hn ht (by linarith)).trans (kernel_low hu hf ht' b)),?_⟩
  exact kernel_upper hu hf hn ht' (by nlinarith)

end Cycles.Optic
