module

public import Cycles.Kinetic

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

variable {v : Vec (Fin n)}
local notation "P" => parity (Fin n)
local notation "X₀" => ex (0:Fin n)
local notation "S" => shift (1:Fin n)

variable {Q : Matrix (Fin n) (Fin n) ℝ} {levels : Fin n → ℝ} {E : ℝ}
local notation "D" => lowerOp (periodic n)
local notation "B" => block 1 (periodic n)

theorem charge_comm (a i j : Fin n) :
    D a * ((D i)ᵀ * D j) - ((D i)ᵀ * D j) * D a =
      if a = i then (4:ℝ) • D j else 0 := by
  have ha := lower_adj (periodic_orthogonal n) a i
  have hb := eq_neg_of_add_eq_zero_left (lower_lower (periodic_orthogonal n) a j)
  rw [← mul_assoc,mul_assoc (D i)ᵀ,← neg_eq_iff_eq_neg.mpr hb, mul_neg,sub_neg_eq_add,
    ← mul_assoc (D i)ᵀ,← add_mul,ha]
  split <;> simp

theorem lower_comm (i : Fin n) :
    D i * fEnergy n - fEnergy n * D i = (2:ℝ) • ∑ j, B i j • D j := by
  have hh : (∑ a, ∑ j, B a j • ((D a)ᵀ * D j)) = (2:ℝ) • fEnergy n :=
    square (periodic_orthogonal n) (per_symm n)
  have hh' := congrArg (fun M => D i * M - M * D i) hh
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_sub_distrib,← smul_sub,charge_comm,smul_ite,smul_zero] at hh'
  rw [sum_comm] at hh'
  simp only [sum_ite_eq,mem_univ,ite_true] at hh'
  apply (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0))
  dsimp only
  rw [← hh',smul_smul,show (2:ℝ)*2 = 4 by norm_num,Finset.smul_sum]
  exact sum_congr rfl fun j _ => smul_comm _ _ _

theorem channel_comm (hf : Frame B Q levels) (a : Fin n) :
    channel Q a * fEnergy n - fEnergy n * channel Q a = (2*levels a) • channel Q a := by
  simp only [channel,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_sub_distrib,← smul_sub,lower_comm]
  rw [mul_smul]
  simp only [smul_comm (Q _ a) (2:ℝ),← Finset.smul_sum]
  congr 1
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_smul]
  have h := congrFun (hf.eigen a) j
  rw [← per_symm n] at h
  simp only [mulVec,dotProduct,transpose_apply,col_apply,Pi.smul_apply,smul_eq_mul] at h
  simp only [mul_comm (Q _ a) (B _ _),h]

theorem f_lower_energy (hf : Frame B Q levels) (hv : fEnergy n *ᵥ v = E • v) (a : Fin n) :
    fEnergy n *ᵥ (channel Q a *ᵥ v) = (E-2*levels a) • (channel Q a *ᵥ v) := by
  have he := channel_comm hf a
  have ha : fEnergy n * channel Q a =
      channel Q a * fEnergy n - (2*levels a) • channel Q a := by rw [← he,sub_sub_cancel]
  rw [mulVec_mulVec,ha,sub_mulVec,smul_mulVec,← mulVec_mulVec,hv,mulVec_smul,sub_smul]

end Cycles.Spin
