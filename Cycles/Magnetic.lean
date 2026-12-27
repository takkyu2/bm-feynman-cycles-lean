module

public import Cycles.Mark
public import Cycles.BlockMean
public import Cycles.CHeat
public import Cycles.Phase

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

def tested (d : Fin N → ℝ) (v : Fin N → ℤ) := ∑ i, d i * (v i:ℝ)

def character (d : Fin N → ℝ) (s : ℝ) (v : Fin N → ℤ) := unit (s * tested d v)

theorem character_zero (d : Fin N → ℝ) (s : ℝ) : character d s 0 = 1 := by
  simp [character,tested,CForm.unit_zero]

theorem character_mul (d : Fin N → ℝ) (s : ℝ) (u v : Fin N → ℤ) :
    character d s (u+v) = character d s u * character d s v := by
  simp only [character,tested,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,CForm.unit_plus]

def H (w : Labels L) (a : Bool) (d : Fin N → ℝ) (s : ℝ) :=
  base L • (1 : Matrix (Hall w N) (Hall w N) ℂ) - wave w a (character d s)

theorem wave_phase (a : Bool) (d : Fin N → ℝ) (s : ℝ) (x y : Hall w N) :
    wave w a (character d s) x y =
      ∑ j, (bose (named x) (named y) j:ℂ) * unit (s * phase a d (named x) j) := by
  simp only [wave,of_apply,Complex.real_smul,character,tested,phase]

theorem phase_flip (a : Bool) (d : Fin N → ℝ) {x y : Named L N} {j : Ticket L N}
    (h : rate x y j ≠ 0) : phase a d y j = -phase a d x j := by
  cases j with
  | none => simp [phase,jump]
  | some z =>
    rcases z with ⟨b,i⟩
    have hm : moves x y b i := by by_contra hn;simp [rate,hn] at h
    rw [kick_apply,kick_apply,hm.1.2.1]
    rcases g_cases x.1.spin b.1 with he|he <;>
      by_cases hb : b.1.2 = a <;> norm_num [kick,diff_flip,hb,he]

theorem phase_bd (a : Bool) (hd : ∀ i, |d i| ≤ 1) (x : Named L N) (j : Ticket L N) :
    |phase a d x j| ≤ 1 := by
  cases j with
  | none => simp [phase,jump]
  | some z =>
    rcases z with ⟨b,i⟩
    rw [kick_apply,kick];split_ifs <;> simp [hd]

theorem conjugate (w : Labels L) (a : Bool) (d : Fin N → ℝ) (s : ℝ) :
    (H w a d s)ᴴ = H w a d s := by
  have he : (wave w a (character d s))ᴴ = wave w a (character d s) := by
    ext x y : 1
    rw [conjTranspose_apply,Complex.star_def,wave_phase,wave_phase,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [balanced (named y),map_mul,Complex.conj_ofReal]
    by_cases hn : rate (named x) (named y) j = 0
    · simp [bose,hn]
    rw [phase_flip a d hn,mul_neg,CForm.unit_minus,starRingEnd_self_apply]
  rw [H,conjTranspose_sub,he,conjTranspose_smul,conjTranspose_one,star_trivial]

theorem change_H (w : Labels L) (a : Bool) (d : Fin N → ℝ) (s : ℝ) (p : Perm N)
    (x y : Hall w N) :
    H w a (d ∘ p) s ((rename w N).act x p) ((rename w N).act y p) = H w a d s x y := by
  have he : (rename w N).act x p = (rename w N).act y p ↔ x = y :=
    ((rename w N).equ p).injective.eq_iff
  simp only [H,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,he,wave_phase]
  congr 1
  refine sum_equiv (ticket L p) (by simp) fun j _ => ?_
  rw [change_bose,named_act,change_phase]

theorem heat_H (w : Labels L) (a : Bool) (d : Fin N → ℝ) (s t : ℝ) :
    CForm.kernel (H w a d s) t = amplitude w t a (character d s) := by
  rw [CForm.kernel,H,smul_sub,smul_smul,neg_smul,sub_neg_eq_add,
    add_comm _ (t • wave w a (character d s)),Kernel.exp_shift];rfl

def cosine (d : Fin N → ℝ) (s : ℝ) (v : Fin N → ℤ) := Real.cos (s * tested d v)

theorem cos_sum (a : Bool) (d : Fin N → ℝ) (t s : ℝ) (p : Perm N) (x : Hall w N) :
    HasSum (fun k => factor L t k * ∑ r : Trail L N k, closed (named x) p r *
      cosine d s (travel a (named x) r))
      ((CForm.kernel (H w a d s) t x ((rename w N).act x p)).re) := by
  rw [heat_H]
  have hh := (amplitude_sum t a (character_zero d s) (character_mul d s) x p).map
    Complex.reAddGroupHom Complex.continuous_re
  refine hh.congr_fun fun k => ?_
  simp only [Function.comp_apply,show ∀ z, Complex.reAddGroupHom z = z.re from fun _ => rfl,
    Complex.smul_re,Complex.re_sum,smul_eq_mul,character,CForm.unit_re,cosine]

theorem characteristic (w : Labels L) (a : Bool) (d : Fin N → ℝ) (s t : ℝ) (p : Perm N) :
    obs w t a p (cosine d s) =
      CForm.observe (H w a d s) t ((rename w N).equ p) := by
  unfold obs
  have h := hasSum_sum (s := univ) (f := fun (x : Hall w N) k =>
    factor L t k * ∑ r : Trail L N k, closed (named x) p r * cosine d s (travel a (named x) r))
    (a := fun x => (CForm.kernel (H w a d s) t x ((rename w N).act x p)).re)
    (fun x _ => cos_sum a d t s p x)
  refine HasSum.tsum_eq (h.congr_fun fun k => ?_)
  rw [block,Finset.mul_sum]

end Cycles.Mark
