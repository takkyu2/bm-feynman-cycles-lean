module

public import Cycles.Expand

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

/-- A polynomial moment bound on the *unnormalized* measure with fixed seam.
Increase the time by only one inverse volume. -/
def longer (L : ℕ) := (1+1/((beta L)*(volume L:ℝ)))*beta L

theorem longer_diff (L : ℕ) : longer L - beta L = 1/(volume L:ℝ) := by
  have hb := beta_pos L
  have hv : (0:ℝ) < volume L := Nat.cast_pos.mpr (vol_pos L)
  rw [longer];field_simp;ring

theorem longer_le (L : ℕ) : beta L ≤ longer L :=
  sub_nonneg.mp ((longer_diff L).symm ▸ (by positivity : (0:ℝ) ≤ 1/volume L))

theorem longer_seam (hl : Late L) (h : Fits w N) (p : Perm N) :
    seam w N (longer L) p ≤ 2 := by
  obtain ⟨U,ev,hu⟩ := RForm.split (G_symm w N)
  refine (seam_bound w N _ p).trans (le_trans ?_
    (show (heat (beta L) (G w N)).trace ≤ 2 from hl.bound h 1))
  rw [hu.trace,hu.trace]
  refine sum_le_sum fun i _ => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (longer_le L)) ?_)
  rcases (gap_result h).band hu i with ⟨he,_⟩ | ⟨he,_⟩
  · exact he.ge
  linarith only [he,gap_pos L]

theorem ticket_bound {D : ℝ} (hd : 1 ≤ D) (k : ℕ) :
    (k:ℝ)^4 ≤ 24*(2*D)^4 * (1+1/D)^k := by
  have hd' : 0 < D := lt_of_lt_of_le one_pos hd
  have hi : 1/(2*D) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have he : Real.exp (1/(2*D)) ≤ 1+1/D := by
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) hi).trans ?_
    rw [div_le_iff₀ (by linarith)]
    field_simp;linarith
  have hh := Real.pow_div_factorial_le_exp ((k:ℝ)*(1/(2*D))) (by positivity) 4
  rw [Real.exp_nat_mul] at hh
  norm_num [Nat.factorial] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.exp_pos _).le he k) (show 0 ≤ 24*(2*D)^4 by positivity))
  field_simp at hh ⊢
  linarith only [hh]

def cost4 (L : ℕ) := (384*Real.exp 56) * (period L:ℝ)^20

theorem cost4_nn (L : ℕ) : 0 ≤ cost4 L := by unfold cost4;positivity

theorem tilt (L k : ℕ) :
    factor L (beta L) k * (k:ℝ)^4 ≤ cost4 L * factor L (longer L) k := by
  have hb := beta_pos L
  have hv : (0:ℝ) < volume L := Nat.cast_pos.mpr (vol_pos L)
  have hw := one_le_pow₀ (width_ge L) (n := 2)
  rw [width_sq,mul_comm] at hw
  have he : Real.exp (-(beta L)*base L) ≤ Real.exp 56 * Real.exp (-(longer L)*base L) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have hl : (longer L - beta L) * base L ≤ 56 := by
      rw [longer_diff,one_div,inv_mul_le_iff₀ hv,mul_comm]; exact (base_bounds L).2
    linarith only [hl]
  refine (mul_le_mul_of_nonneg_left (ticket_bound hw k) (factor_nn hb.le _ _)).trans ?_
  rw [factor,factor]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (show (0:ℝ) ≤ (beta L)^k/k.factorial by positivity)) (by positivity)).trans_eq ?_
  rw [show (longer L)^k = (1+1/(beta L*volume L))^k*(beta L)^k by rw [longer,mul_pow],
    show cost4 L = Real.exp 56 * (24*(2*(beta L*volume L))^4) by
      rw [cost4,beta,volume,Nat.cast_pow];ring]
  ring

def disp (L : ℕ) (d : Fin N → ℝ) (v : Fin N → ℤ) := tested d v / width L

theorem disp_bound (L : ℕ) (hd : ∀ i, |d i| ≤ 1) (v : Fin N → ℤ) :
    |disp L d v| ≤ ∑ i, |(v i:ℝ)| := by
  rw [disp,abs_div,abs_of_pos (width_pos _)]
  refine (div_le_self (abs_nonneg _) (width_ge L)).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hd i)

theorem disp_power (L : ℕ) (hd : ∀ i, |d i| ≤ 1) (m : ℕ) :
    Moderate (fun v => disp L d v ^ m) 1 m :=
  ⟨zero_le_one,fun v => by
    rw [abs_pow,one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (disp_bound L hd v) _⟩

theorem fourth (hl : Late L) (h : Fits w N) (a : Bool) (p : Perm N) (hd : ∀ i, |d i| ≤ 1) :
    obs w (beta L) a p (fun v => disp L d v ^ 4) ≤ cost4 L * 2 := by
  have hb := beta_pos L
  have ht := obs_sum a p w (hb.le.trans (longer_le L)) (moderate_const N 1)
  rw [obs_const,mul_one] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (longer_seam hl h p) (cost4_nn L))
  refine hasSum_le ?_ (obs_sum a p w hb.le (disp_power L hd 4)) (ht.mul_left (cost4 L))
  intro k
  simp only [block,Finset.mul_sum,mul_one]
  refine sum_le_sum fun x _ => sum_le_sum fun r _ => ?_
  rw [mul_left_comm,mul_comm (factor L (longer L) k),mul_left_comm (cost4 L)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (tilt L k)) (closed_nonneg _ _ _)
  refine mul_le_mul_of_nonneg_left ?_ (factor_nn hb.le _ _)
  rw [← abs_of_nonneg (show 0 ≤ disp L d (travel a (named x) r) ^ 4 by positivity),abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((disp_bound L hd _).trans (Path.cost _ _ _)) _

end Cycles.Mark
