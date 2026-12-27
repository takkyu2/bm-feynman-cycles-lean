module

public import Cycles.MixGap

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

theorem mat_vac (w : Labels L) (N : ℕ) (p : Perm N) :
    (rename w N).matrix p *ᵥ vac w N = vac w N := by
  funext x; rw [Swap.Action.mat_vec];rfl

theorem mat_unit (p : Perm N) (f : Hall w N → ℝ) :
    ((rename w N).matrix p *ᵥ f) ⬝ᵥ ((rename w N).matrix p *ᵥ f) = f ⬝ᵥ f := by
  simp only [dotProduct,Swap.Action.mat_vec]
  exact Equiv.sum_comp ((rename w N).equ p) fun x => f x * f x

theorem seam_close (h : Fits w N) (t : ℝ) (p : Perm N) :
    |seam w N t p - 1| ≤ (heat t (G w N)).trace - 1 := by
  obtain ⟨U,d,hu⟩ := RForm.split (G_symm w N)
  let e := vac w N
  let A := (rename w N).matrix p
  have hs : ∑ i, (e ⬝ᵥ U.col i)^2 = 1 := (hu.norm_sum _).trans (vac_unit h)
  rw [← seam_tr,trace_mul_comm,hu.sub_ground (G_symm w N) (vac_unit h) (G_vac w N),
    hu.heat,trace_spectral]
  conv_lhs => arg 1;rw [← hs,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  change |Real.exp (-t*d i) * (U.col i ⬝ᵥ A *ᵥ U.col i) - (e ⬝ᵥ U.col i)^2| ≤
    (1-(e ⬝ᵥ U.col i)^2)*Real.exp (-t*d i)
  rcases (gap_result h).band hu i with ⟨hd,he⟩|⟨_,he⟩
  · have hj := overlap_one (vac_unit h) (hu.unit i) he
    have ha : A *ᵥ U.col i = U.col i := by
      rw [hj,mulVec_smul,show A *ᵥ vac w N = _ from mat_vac w N p]
    change (e ⬝ᵥ U.col i)^2 = 1 at he
    rw [ha,hu.unit,he,hd];simp
  have hl := twice (U.col i) (A *ᵥ U.col i)
  rw [show (A *ᵥ U.col i) ⬝ᵥ (A *ᵥ U.col i) = _ from mat_unit p (U.col i),hu.unit] at hl
  change e ⬝ᵥ U.col i = 0 at he
  rw [he,zero_pow (by decide : 2 ≠ 0),sub_zero,sub_zero,one_mul,abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (by linarith only [hl])

def tailQ (L : ℕ) (b : ℝ) :=
  441 * (period L:ℝ)^4 * Real.exp (-(b / 10000000000)*period L)

def error (L : ℕ) (b : ℝ) := 2*tailQ L b + 2*(spinRatio L (b/2*beta L) - 1)

theorem tail_nn (L : ℕ) (b : ℝ) : 0 ≤ tailQ L b := by unfold tailQ;positivity

theorem error_nn (L : ℕ) (b : ℝ) : 0 ≤ error L b :=
  add_nonneg (mul_nonneg (by norm_num) (tail_nn L b))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Spin.spin_lb _ _)))

variable {b : ℝ}

theorem tail_rapid (hb : 0 < b) : Rapid (fun L => tailQ L b) := by
  simpa only [tailQ,mul_assoc] using
    ((Rapid.exponential (show 0 < b / 10000000000 by positivity)).poly 4).const_mul 441

theorem error_rapid (hb : 0 < b) : Rapid (fun L => error L b) :=
  ((tail_rapid hb).const_mul 2).add
    ((Spin.spin_decay (show 0 < b/2 by positivity)).const_mul 2)

theorem tail_bound (h : Fits w N) (hb : 0 < b) :
    Swap.ratio N (b*beta L/2*gamma L) ≤ tailQ L b := by
  have hl : (0:ℝ) < period L := Nat.cast_pos.mpr (period_pos _)
  have he : -(b*beta L)*gap L = -(b / 10000000000)*period L := by
    rw [beta,gap,volume,Nat.cast_pow]
    field_simp
  refine (q_bound h (mul_pos hb (beta_pos L)).le).trans ?_
  rw [tailQ,he]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hn : (N:ℝ) ≤ 21 * volume L := by exact_mod_cast h.bounds.2
  refine (pow_le_pow_left₀ (by positivity) hn 2).trans_eq ?_
  rw [volume,Nat.cast_pow];ring

theorem trace_close (h : Fits w N) (hb : 0 < b) (hs : tailQ L b ≤ 1/2) :
    (heat (b*beta L) (G w N)).trace - 1 ≤ error L b := by
  have hq := tail_bound h hb
  have ht := return_bound h (mul_pos hb (beta_pos L)).le (hq.trans hs)
  rw [show b * beta L / 2 = b/2 * beta L by ring] at ht hq
  have he := mul_le_mul_of_nonneg_right (hq.trans hs) (sub_nonneg.mpr (Spin.spin_lb L (b/2*beta L)))
  rw [error]
  linarith only [he,ht,hq]

theorem tail_small (hb : 0 < b) : ∀ᶠ L in atTop, tailQ L b ≤ 1/2 :=
  (tail_rapid hb).tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

end Cycles.Mark
