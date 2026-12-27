module

public import Cycles.Mixing
public import Cycles.Paths

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512

variable {𝕜 : Type} [RCLike 𝕜] {φ : (Fin N → ℤ) → 𝕜}

def wave (w : Labels L) (a : Bool) (φ : (Fin N → ℤ) → 𝕜) :
    Matrix (Hall w N) (Hall w N) 𝕜 :=
  of fun x y => ∑ j, bose (named x) (named y) j • φ (jump a (named x) j)

def gauge (x y : Hall w N) : ℝ := root (named y) / root (named x)

theorem wave_entry (a : Bool) (φ : (Fin N → ℤ) → 𝕜) (x y : Hall w N) :
    wave w a φ x y = gauge x y • twisted L a φ (named x) (named y) := by
  rw [wave,twisted,of_apply,of_apply,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul,show bose (named x) (named y) j =
    gauge x y * rate (named x) (named y) j by rw [bose,gauge];ring]

theorem wave_pow (a : Bool) (φ : (Fin N → ℤ) → 𝕜) (k : ℕ) (x y : Hall w N) :
    (wave w a φ ^ k) x y = gauge x y • (twisted L a φ ^ k) (named x) (named y) := by
  induction k generalizing x with
  | zero =>
    by_cases h : x = y
    · subst y;rw [pow_zero,pow_zero,Matrix.one_apply_eq,Matrix.one_apply_eq,gauge,
        div_self (root_pos _).ne',one_smul]
    simp only [pow_zero,Matrix.one_apply,ite_eq_right h,ite_eq_right (named_inj.ne h),smul_zero]
  | succ k ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply,Finset.smul_sum]
    refine Fintype.sum_of_injective named named_inj _ _ ?_ fun z => ?_
    · intro i hi
      have hz : twisted L a φ (named x) i = 0 := by
        refine sum_eq_zero fun j _ => ?_
        have he : rate (named x) i j = 0 := by by_contra hn;exact hi (reach hn)
        rw [he,zero_smul]
      rw [hz,zero_mul,smul_zero]
    rw [wave_entry,ih,smul_mul_assoc,mul_smul_comm,smul_smul,
      show gauge x z * gauge z y = gauge x y by
        unfold gauge;rw [mul_comm,div_mul_div_cancel₀ (root_pos (named z)).ne']]

theorem closed_wave (a : Bool) (he : φ 0 = 1) (hm : ∀ u v, φ (u+v) = φ u * φ v)
    (x : Hall w N) (p : Perm N) (k : ℕ) :
    (∑ r : Trail L N k, closed (named x) p r • φ (travel a (named x) r)) =
      (wave w a φ ^ k) x ((rename w N).act x p) := by
  rw [wave_pow,show gauge x ((rename w N).act x p) = 1 from div_self (root_pos (named x)).ne',
    one_smul,named_act,← path_power a he hm]
  exact sum_congr rfl fun r _ => by simp only [closed,ite_smul,zero_smul]

def factor (L : ℕ) (t : ℝ) (k : ℕ) :=
  Real.exp (-t * base L) * (t^k/k.factorial)

theorem factor_nn {t : ℝ} (ht : 0 ≤ t) (L k : ℕ) : 0 ≤ factor L t k := by
  unfold factor;positivity

def amplitude (w : Labels L) (t : ℝ) (a : Bool) (φ : (Fin N → ℤ) → 𝕜) :=
  Real.exp (-t * base L) • NormedSpace.exp (t • wave w a φ)

theorem amplitude_sum (t : ℝ) (a : Bool) (he : φ 0 = 1) (hm : ∀ u v, φ (u+v) = φ u * φ v)
    (x : Hall w N) (p : Perm N) :
    HasSum (fun k => factor L t k • (∑ r : Trail L N k,
      closed (named x) p r • φ (travel a (named x) r)))
      (amplitude w t a φ x ((rename w N).act x p)) := by
  rw [amplitude,Matrix.smul_apply]
  refine ((Kernel.matrix_series_entry (t • wave w a φ) x ((rename w N).act x p)).const_smul
    (Real.exp (-t * base L))).congr_fun fun k => ?_
  rw [closed_wave a he hm,smul_pow,Matrix.smul_apply,smul_smul,smul_smul,factor,
    div_eq_mul_inv,mul_comm (t^k),mul_assoc (Real.exp _)]

theorem flat (w : Labels L) (N : ℕ) (t : ℝ) (a : Bool) :
    amplitude w t a (fun _ : Fin N → ℤ => (1:ℝ)) = heat t (G w N) := by
  have hw : wave w a (fun _ : Fin N → ℤ => (1:ℝ)) = walk w N := by
    ext x y;simp [wave,walk]
  rw [amplitude,G_heat,hw]

end Cycles.Mark
