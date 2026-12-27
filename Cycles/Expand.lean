module

public import Cycles.Scale
public import Cycles.Mixing

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

open scoped ComplexConjugate
open CForm (n2 unit)
variable {t s z : ℝ} {p : Perm N}

variable {U : Matrix (Hall w N) (Hall w N) ℂ} {ev : Hall w N → ℝ}

theorem expansion (h : Fits w N) (hd : ∀ i, |d i| ≤ 1) (hz : 0 < z) (hz' : z ≤ 1)
    (hl : 1000 ≤ beta L * gap L)
    (hu : CForm.Frame (H w a d (z / width L)) U ev)
    {i : Hall w N} (hi : ∀ j, ev i ≤ ev j) :
    |Real.exp (-(beta L) * ev i) - (1-z^2*(quad w a d / volume L)/2)| ≤ 1000*z^3 := by
  let q := z / width L
  have hb := beta_pos L
  have hv : (0:ℝ) < volume L := Nat.cast_pos.mpr (vol_pos L)
  have hq : 0 ≤ q := div_nonneg hz.le (width_pos L).le
  have hq' : q ≤ z := div_le_self hz.le (width_ge L)
  have he : 0 ≤ ev i := (energy_nn a d _ (U.col i)).trans_eq (hu.form i)
  have hs : beta L * q^2 * volume L = z^2 := phase_scale L z
  have hb' : beta L * q^2 * base L ≤ 56*z^2 := by
    linarith only [hs,mul_le_mul_of_nonneg_left (base_bounds L).2 (mul_nonneg hb.le (sq_nonneg q))]
  have hr : beta L * q^2 * quad w a d ≤ 40*z^2 := by
    linarith only [hs,mul_le_mul_of_nonneg_left (quad_upper h a hd) (mul_nonneg hb.le (sq_nonneg q))]
  have hx : beta L*(2*ev i) ≤ beta L*q^2*quad w a d := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (min_upper h hu hi) hb.le
  have hd₀ : 0 ≤ 1 - ‖component (U.col i)‖^2 := by
    have ht := CForm.n2_nn (dress (offset (divide (U.col i))
      (component (dress (divide (U.col i))))))
    rwa [fluct h,dress_divide,hu.unit] at ht
  have hd₁ : 1 - ‖component (U.col i)‖^2 ≤ z^2 := by
    have hn := noise (s := q) h a hd hq (hu.unit i)
    rw [hu.form] at hn
    linarith only [hb',hr,hx,mul_le_mul_of_nonneg_right hl hd₀,
      mul_le_mul_of_nonneg_left hn hb.le,sq_nonneg z]
  have hl' := reverse_bound h a hd hq (hq'.trans hz') hz.le (hu.unit i)
  rw [hu.form] at hl'
  rw [show -(beta L) * ev i = -(beta L*(2*ev i)/2) by ring,
    show z^2*(quad w a d / volume L) = beta L*q^2*quad w a d by rw [← hs];field_simp]
  apply exp_quad hz.le hz' (by positivity) hr hx
  apply scaled_lower hz hz' hq hq' hd₀ hd₁ hb' hr hx
  linarith only [mul_le_mul_of_nonneg_left hl' hb.le]

def Late (L : ℕ) :=
  1000 ≤ beta L * gap L ∧ tailQ L 1 ≤ 1/2 ∧ error L 1 ≤ 1 ∧
    tailQ L (1/2) ≤ 1/2 ∧ error L (1/2) ≤ 1

theorem eventually_late : ∀ᶠ L in atTop, Late L := by
  have hh : 0 < (1:ℝ)/2 := by norm_num
  have he {b : ℝ} (hb : 0 < b) : ∀ᶠ L in atTop, error L b ≤ 1 :=
    (error_rapid hb).tendsto.eventually (ge_mem_nhds one_pos)
  filter_upwards [late_gap,tail_small one_pos,he one_pos,tail_small hh,he hh] with L h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem Late.first (hl : Late L) (h : Fits w N) :
    (heat (beta L) (G w N)).trace - 1 ≤ error L 1 := by
  simpa only [one_mul] using trace_close h one_pos hl.2.1

theorem Late.near (hl : Late L) (h : Fits w N) (p : Perm N) :
    |seam w N (beta L) p - 1| ≤ error L 1 := (seam_close h _ _).trans (hl.first h)

theorem Late.bound (hl : Late L) (h : Fits w N) (p : Perm N) :
    seam w N (beta L) p ≤ 2 := by
  linarith only [(abs_le.mp (hl.near h p)).2,hl.2.2.1]

theorem Late.half_trace (hl : Late L) (h : Fits w N) :
    (heat (beta L / 2) (G w N)).trace ≤ 2 := by
  have ht := trace_close h (show 0 < (1:ℝ)/2 by norm_num) hl.2.2.2.1
  rw [one_div,inv_mul_eq_div] at ht
  linarith only [ht,hl.2.2.2.2]

def residual (L : ℕ) := 2*Real.exp (-(1/160000000000)*period L)

theorem residual_rapid : Rapid residual :=
  (Rapid.exponential (show 0 < (1:ℝ)/160000000000 by norm_num)).const_mul 2

theorem cosine_close (hl : Late L) (h : Fits w N) (a : Bool)
    (hd : ∀ i, |d i| ≤ 1) (hp : d ∘ p = d) (hz : 0 < z) (hz' : z ≤ 1) :
    |obs w (beta L) a p (cosine d (z/width L)) - (1-z^2*(quad w a d/volume L)/2)| ≤
      residual L + 1000*z^3 := by
  obtain ⟨U,ev,hu⟩ := CForm.split (conjugate w a d (z/width L))
  have : Nonempty (Hall w N) :=
    ⟨⟨fun _ => true,Classical.choice (seats_nonempty (size_full _ h))⟩⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ ev univ_nonempty
  have hm := fun j => hi j (mem_univ j)
  have hq : 0 ≤ z/width L := div_nonneg hz.le (width_pos _).le
  obtain ⟨he,ho,hg⟩ := above h hd hq (rate_small hl.1 hz.le hz') hu hm
  have hin := invariant hp hu (fun j hj => he.trans_le (hg j hj)) ho
  rw [characteristic]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (expansion h hd hz hz' hl.1 hu hm))
  refine (hu.remainder (beta_pos L).le _ i hin hg).trans ?_
  have ht := (diamagnetic w a d (z/width L) (half_pos (beta_pos L)).le).trans (hl.half_trace h)
  rw [show -(beta L/2)*(gap L/8) = -(1/160000000000)*period L by
    linarith only [scale_gap L],residual,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

end Cycles.Mark
