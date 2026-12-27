module

public import Cycles.Magnetic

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

variable {f g : Test N} {b c : ℝ} {k l : ℕ}

theorem obs_mono (w : Labels L) (p : Perm N) (a : Bool) (ht : 0 ≤ t)
    (hf : Moderate f b k) (hg : Moderate g c l) (h : ∀ r, f r ≤ g r) :
    obs w t a p f ≤ obs w t a p g := by
  rw [obs,obs]
  refine (obs_sum a p w ht hf).summable.tsum_le_tsum ?_ (obs_sum a p w ht hg).summable
  intro n
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (h _) (closed_nonneg _ _ _)) (factor_nn ht _ _)

theorem obs_add (w : Labels L) (p : Perm N) (a : Bool) (ht : 0 ≤ t)
    (hf : Moderate f b k) (hg : Moderate g c l) :
    obs w t a p (fun r => f r + g r) = obs w t a p f + obs w t a p g := by
  apply HasSum.tsum_eq
  refine ((obs_sum a p w ht hf).add (obs_sum a p w ht hg)).congr_fun fun i => ?_
  simp only [block,mul_add,sum_add_distrib]

theorem obs_sub (w : Labels L) (p : Perm N) (a : Bool) (ht : 0 ≤ t)
    (hf : Moderate f b k) (hg : Moderate g c l) :
    obs w t a p (fun r => f r - g r) = obs w t a p f - obs w t a p g := by
  apply HasSum.tsum_eq
  refine ((obs_sum a p w ht hf).sub (obs_sum a p w ht hg)).congr_fun fun i => ?_
  simp only [block,mul_sub,sum_sub_distrib]

theorem obs_mul (w : Labels L) (p : Perm N) (a : Bool) (t c : ℝ) (f : Test N) :
    obs w t a p (fun r => c * f r) = c * obs w t a p f := by
  have he (i) : block w t a p (fun r => c * f r) i = c * block w t a p f i := by
    simp only [block,Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun _ _ => by ring
  simp only [obs,he,tsum_mul_left]

theorem obs_div (w : Labels L) (p : Perm N) (a : Bool) (t c : ℝ) (f : Test N) :
    obs w t a p (fun r => f r / c) = obs w t a p f / c := by
  simp only [div_eq_inv_mul,obs_mul]

theorem obs_finset {α : Type} (w : Labels L) (p : Perm N) (a : Bool) (ht : 0 ≤ t)
    (S : Finset α) (F : α → Test N)
    (hf : ∀ i ∈ S, Moderate (F i) b k) :
    obs w t a p (fun r => ∑ i ∈ S, F i r) = ∑ i ∈ S, obs w t a p (F i) := by
  apply HasSum.tsum_eq
  refine (hasSum_sum (s := S) (f := fun i => block w t a p (F i))
    (fun i hi => obs_sum a p w ht (hf i hi))).congr_fun fun n => ?_
  simp only [block,Finset.mul_sum]
  conv_lhs => arg 2;ext;rw [sum_comm]
  rw [sum_comm]

theorem cosine_bd (d : Fin N → ℝ) (s : ℝ) : Moderate (cosine d s) 1 0 :=
  ⟨zero_le_one,fun _ => by rw [pow_zero,one_mul];exact Real.abs_cos_le_one _⟩

theorem diamagnetic (w : Labels L) (a : Bool) (d : Fin N → ℝ) (s : ℝ) (ht : 0 ≤ t) :
    CForm.observe (H w a d s) t 1 ≤ (heat t (G w N)).trace := by
  have he : (rename w N).equ 1 = (1 : Equiv.Perm (Hall w N)) := Equiv.ext fun _ => rfl
  rw [← he,← characteristic]
  have hh := obs_mono w 1 a ht (cosine_bd d s) (moderate_const N 1)
    (fun _ => Real.cos_le_one _)
  rwa [obs_const,seam_one,mul_one] at hh

theorem base_bounds (L : ℕ) : 0 ≤ base L ∧ base L ≤ 56*volume L := by
  let η : Word L := fun _ => true
  have he := psi_eigen L
  rw [Spin.spin_eq] at he
  have hr : ∑ b, ratio η b = -spinFloor L - zz η := by
    simpa only [ratio,Spin.ratio,Spin.turn_eq,flip,Spin.links,Spin.sign,zz] using
      Spin.ratio_sum psi_pos he η
  have hn := sum_nonneg (s := univ) fun b _ => (ratio_pos η b).le
  have hu := sum_le_sum (s := univ) fun b _ => (ratio_bd η b).2
  rw [sum_const,card_univ,nsmul_eq_mul,card_Bit,Nat.cast_mul,Nat.cast_ofNat] at hu
  have hb := abs_le.mp (zz_bound η)
  unfold base
  unfold Path.shift at hb ⊢
  constructor <;> linarith

end Cycles.Mark
