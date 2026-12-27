module

public import Cycles.RatioLaw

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

variable {C D : Finset (Fin N)} {r x y : ℝ} {m : ℕ}

theorem short_side {u v c : ℝ} (hc : 0 ≤ c) (hu : u ≤ 4) (hv : v ≤ 4)
    (hs : ¬ (c ≤ u ∧ c ≤ v)) : u*v ≤ 4*c ∨ (u ≤ 0 ∧ v ≤ 0) := by
  by_cases h₁ : u ≤ 0
  · by_cases h₂ : v ≤ 0
    · exact Or.inr ⟨h₁,h₂⟩
    exact Or.inl ((mul_nonpos_of_nonpos_of_nonneg h₁ (le_of_not_ge h₂)).trans (by positivity))
  by_cases h₂ : v ≤ 0
  · exact Or.inl ((mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge h₁) h₂).trans (by positivity))
  left
  by_cases h : c ≤ u
  · exact mul_le_mul hu (le_of_not_ge (fun he => hs ⟨h,he⟩)) (le_of_not_ge h₂) (by norm_num)
  rw [mul_comm]
  exact mul_le_mul hv (le_of_not_ge h) (le_of_not_ge h₁) (by norm_num)

theorem small_opposite {u v c : ℝ} (hc : 0 ≤ c) (hu : |u| ≤ 4) (hv : |v| ≤ 4)
    (h : ¬ (c ≤ u ∧ c ≤ -v)) (h' : ¬ (c ≤ v ∧ c ≤ -u)) : -(u*v) ≤ 4*c := by
  rcases short_side hc (abs_le.mp hu).2 (neg_le.mp (abs_le.mp hv).1) h with he|he
  · simpa only [mul_neg] using he
  rcases short_side hc (abs_le.mp hv).2 (neg_le.mp (abs_le.mp hu).1) h' with hn|hn
  · linarith only [hn]
  linarith only [mul_nonneg_of_nonpos_of_nonpos he.1 hn.1,hc]

theorem large_side {v : ℝ} (h : 4 ≤ |z*x|) (hv : |z*v| ≤ |z*x|) :
    -z^2*(x*v) ≤ 4*remainder z x := by
  have he : -z^2*(x*v) ≤ |z*x| * |z*v| := by
    rw [← abs_mul];exact le_trans (le_of_eq (by ring : -z^2*(x*v) = -(z*x*(z*v))))
      (neg_le_abs _)
  refine he.trans ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ?_)
  have hl := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at hl
  rw [← sq,sq_abs,remainder]
  linarith only [hl,Real.neg_one_le_cos (z*x)]

theorem truncation {u v c b : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hh : c ≤ u → v ≤ -c → b = 1) (hh' : c ≤ v → u ≤ -c → b = 1) :
    -z^2*(u*v) ≤ 4*remainder z u + 4*remainder z v + 4*(z*c) + 16*b := by
  have hu := remainder_nn z u
  have hv := remainder_nn z v
  have he : 0 ≤ z*c := mul_nonneg hz.le hc
  by_cases ha : |z*u| ≤ 4 ∧ |z*v| ≤ 4
  · by_cases hs : b = 1
    · have hx : |(z*u)*(z*v)| ≤ 4*4 := by rw [abs_mul];gcongr;exact ha.1;exact ha.2
      linarith only [(abs_le.mp hx).1,hu,hv,hs,he]
    have ht := small_opposite he ha.1 ha.2
      (fun h => hs (hh ((mul_le_mul_iff_right₀ hz).mp h.1)
        ((mul_le_mul_iff_right₀ hz).mp (by rw [mul_neg];linarith only [h.2]))))
      (fun h => hs (hh' ((mul_le_mul_iff_right₀ hz).mp h.1)
        ((mul_le_mul_iff_right₀ hz).mp (by rw [mul_neg];linarith only [h.2]))))
    linarith only [hu,hv,ht,hb]
  rcases le_total |z*u| |z*v| with h|h
  · have ht : 4 ≤ |z*v| := le_of_not_ge fun t => ha ⟨h.trans t,t⟩
    linarith only [large_side ht h,hu,hb,he]
  have ht : 4 ≤ |z*u| := le_of_not_ge fun t => ha ⟨t,h.trans t⟩
  linarith only [large_side ht h,hv,hb,he]

theorem event_growth (L : ℕ) (x c : ℝ) : Growth (opposed L x c) 1 0 := by
  refine ⟨zero_le_one,fun N p v => ?_⟩
  rw [opposed,pow_zero,mul_one];split <;> norm_num

theorem event_nn (L : ℕ) (x c : ℝ) (p : Perm N) (v : Fin N → ℤ) :
    0 ≤ opposed L x c N p v := by rw [opposed];split <;> norm_num

theorem event_one (L : ℕ) (hc : C ∈ long p x) (hd : D ∈ long p x) (hne : D ≠ C)
    (v : Fin N → ℤ) {c : ℝ} (hu : c ≤ disp L (mark C) v) (hv : disp L (mark D) v ≤ -c) :
    opposed L x c N p v = 1 := by
  have hb := Real.sqrt_pos.mpr (beta_pos L)
  rw [disp_mark,le_div_iff₀ hb] at hu
  rw [disp_mark,div_le_iff₀ hb,neg_mul] at hv
  rw [opposed,ite_eq_left ⟨C,hc,D,mem_erase.mpr ⟨hne,hd⟩,hu,hv⟩]

theorem event_integral (w : Labels L) (a : Bool) (p : Perm N) (x c : ℝ) :
    Integral w (beta L) a p (opposed L x c N p) (obs w (beta L) a p (opposed L x c N p)) :=
  obs_sum a p w (beta_pos L).le
    (show Moderate (opposed L x c N p) 1 0 from ⟨zero_le_one,(event_growth L x c).2 N p⟩)

theorem truncated (w : Labels L) (a : Bool) (hc : C ∈ long p x) (hd : D ∈ long p x)
    (hne : D ≠ C) (hz : 0 < z) :
    -z^2*product w a p C D ≤ 4*loss w a p (mark C) z + 4*loss w a p (mark D) z +
      (4*(z*z^2))*seam w N (beta L) p + 16*obs w (beta L) a p (opposed L x (z^2) N p) := by
  have hb := (beta_pos L).le
  have ht := (product_integral w a p
    (split_orbits (long_mem hc) (long_mem hd) hne)).scale (-z^2)
  have h₁ := (loss_integral w a p (mark_bd C) z).scale 4
  have h₂ := (loss_integral w a p (mark_bd D) z).scale 4
  have h₃ := (Integral.one w a p hb).scale (4*(z*z^2))
  have h₄ := (event_integral w a p x (z^2)).scale 16
  refine ht.le (((h₁.add h₂).add h₃).add h₄) hb fun v => ?_
  rw [mul_one]
  exact truncation hz (sq_nonneg _) (event_nn L x (z^2) p v)
    (event_one L hc hd hne v) (event_one L hd hc (Ne.symm hne) v)

end Cycles.Mark
