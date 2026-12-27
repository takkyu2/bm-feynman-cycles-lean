module

public import Cycles.Wick

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

theorem strand_comm (f : Fin k → Fin n) (h : ∀ l, i ≠ f l) (j : Fin n) :
    strand majB f * (majB i * majA j) = majB i * majA j * strand majB f := by
  induction k with
  | zero => rw [strand_zero,one_mul,mul_one]
  | succ k ih =>
    have hs : majB (f 0) * (majB i * majA j) = majB i * majA j * majB (f 0) := by
      rw [← mul_assoc,bb_anti (h 0).symm,neg_mul,mul_assoc,
        mul_assoc,ab_anti,Matrix.mul_neg]
    rw [strand_succ,mul_assoc,ih (f ∘ Fin.succ) (fun l => h _),
      ← mul_assoc,hs,mul_assoc]

theorem strand_trans (f : Fin k → Fin n) (h : ∀ l, i ≠ f l) (j : Fin n) :
    (strand majB f)ᵀ * (majB i * majA j) = majB i * majA j * (strand majB f)ᵀ := by
  have he := congrArg Matrix.transpose (strand_comm f h j)
  rw [transpose_mul,transpose_mul,transpose_mul,majB_t,majA_t,mul_neg,ab_anti,neg_neg] at he
  rw [transpose_mul,majB_t,majA_t,mul_neg,ab_anti,neg_neg] at he
  exact he.symm

theorem telescope (f g : Fin k → Fin n) (P : Fin (k+1) → Mat (Fin n))
    (hf : Function.Injective f) (hp : ∀ i, P i * (P i)ᵀ = 1)
    (hl : ∀ i, (P i)ᵀ * P i = 1)
    (he : ∀ i : Fin k, majB (f i) * majA (g i) = (P i.castSucc)ᵀ * P i.succ) :
    (strand majB f)ᵀ * strand majA g =
      ((-1:ℝ)^k) • ((P 0)ᵀ * P (Fin.last k)) := by
  induction k with
  | zero =>
    rw [strand_zero,strand_zero,transpose_one,mul_one,pow_zero,one_smul,
      show Fin.last 0 = 0 from rfl,hl]
  | succ k ih =>
    have h := ih (f ∘ Fin.succ) (g ∘ Fin.succ) (P ∘ Fin.succ)
      (hf.comp (Fin.succ_injective k)) (fun _ => hp _) (fun _ => hl _) (fun i => he i.succ)
    have hs := strand_trans (i := f 0) (f ∘ Fin.succ)
      (fun j he => Fin.succ_ne_zero j (hf he).symm) (g 0)
    rw [strand_succ,strand_succ,transpose_mul,majB_t,mul_neg,neg_mul,mul_assoc,
      ← mul_assoc (majB _),← mul_assoc,hs,mul_assoc,h,he 0,Matrix.mul_smul,
      pow_succ,mul_neg_one,neg_smul]
    simp only [Function.comp_apply,Fin.castSucc_zero,Fin.succ_last]
    rw [← mul_assoc,mul_assoc ((P 0)ᵀ),hp,mul_one]

def skew (i : Fin n) := zed i * ex i

theorem skew_t (i : Fin n) : (skew i)ᵀ = -skew i := by
  rw [skew,transpose_mul,zed_t,ex_t]
  exact zm_anti _ _ (by simp)

theorem skew_norm (i : Fin n) : skew i * (skew i)ᵀ = 1 := by
  rw [skew,transpose_mul,zed_t,ex_t,mul_assoc,← mul_assoc (ex i),ex,mask_sq,one_mul,zed_sq]

theorem ba_prev {i j : Fin n} (h : i.val + 1 = j.val) :
    majB j * majA i = (skew i)ᵀ * skew j := by
  have hs : Iio j = Iic i := by ext k; simp; omega
  have hne : j ≠ i := by omega
  rw [majB,majA,string_mul_of_mem (by simp;omega),← insert_Iio j,mask_insert _ (by simp),hs,
    ← insert_Iio i,mask_insert _ (by simp),mul_assoc (ex j),mul_assoc (ex i),
    mask_sq,mul_one,skew_t,skew,skew,neg_mul,zz_comm j]
  have hm : ex i * zed j = zed j * ex i := zm_comm _ _ (by simp [hne])
  have hc : ex j * ex i = ex i * ex j := mm_comm _ _
  rw [hc,mul_assoc (zed i) (ex i),← mul_assoc (ex i),hm]
  simp only [mul_assoc]

end Cycles.Spin
