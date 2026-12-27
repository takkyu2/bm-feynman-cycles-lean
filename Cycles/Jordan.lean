module

public import Cycles.Ising

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}

/- Real Jordan-Wigner strings. B is i times a self-adjoint Majorana. -/
def stringOp (i : α) (S : Finset α) := zed i * mask S

theorem string_mul_of_not {i j : α} {S T : Finset α} (h : j ∉ S) :
    stringOp i S * stringOp j T = (zed i * zed j) * (mask S * mask T) := by
  rw [stringOp,stringOp,mul_assoc,← mul_assoc (mask S),zm_comm _ _ h]
  simp only [mul_assoc]

theorem string_mul_of_mem {i j : α} {S T : Finset α} (h : j ∈ S) :
    stringOp i S * stringOp j T = -((zed i * zed j) * (mask S * mask T)) := by
  rw [stringOp,stringOp,mul_assoc,← mul_assoc (mask S),zm_anti _ _ h]
  simp only [neg_mul,mul_neg,mul_assoc]

theorem string_anti {i j : α} {S T : Finset α} (h : j ∈ S ↔ i ∉ T) :
    stringOp i S * stringOp j T = -(stringOp j T * stringOp i S) := by
  by_cases hj : j ∈ S
  · rw [string_mul_of_mem hj,string_mul_of_not (h.mp hj),zz_comm,mm_comm]
  have hi : i ∈ T := by by_contra hn;exact hj (h.mpr hn)
  rw [string_mul_of_not hj,string_mul_of_mem hi,neg_neg,zz_comm,mm_comm]

def majA (i : Fin n) := stringOp i (Iio i)
def majB (i : Fin n) := stringOp i (Iic i)

@[simp] theorem majA_t (i : Fin n) : (majA i)ᵀ = majA i := by
  rw [majA,stringOp,transpose_mul,mask_t,zed_t,zm_comm _ _ (by simp)]

@[simp] theorem majB_t (i : Fin n) : (majB i)ᵀ = -majB i := by
  rw [majB,stringOp,transpose_mul,mask_t,zed_t,zm_anti _ _ (by simp)]

@[simp] theorem majA_sq (i : Fin n) : majA i * majA i = 1 := by
  rw [majA,string_mul_of_not (by simp),zed_sq,mask_sq,one_mul]

@[simp] theorem majB_sq (i : Fin n) : majB i * majB i = -1 := by
  rw [majB,string_mul_of_mem (by simp),zed_sq,mask_sq,one_mul]

theorem ab_anti (i j : Fin n) : majA i * majB j = -(majB j * majA i) :=
  string_anti (by simp)

theorem aa_anti {i j : Fin n} (h : i ≠ j) : majA i * majA j = -(majA j * majA i) :=
  string_anti (by simp;omega)

theorem bb_anti {i j : Fin n} (h : i ≠ j) : majB i * majB j = -(majB j * majB i) :=
  string_anti (by simp;omega)

theorem aa_car (i j : Fin n) :
    majA i * majA j + majA j * majA i = if i = j then (2:ℝ) • (1 : Mat (Fin n)) else 0 := by
  by_cases h : i = j
  · subst j
    rw [majA_sq,ite_eq_left rfl,two_smul]
  rw [aa_anti h,neg_add_cancel,ite_eq_right h]

theorem ba_eq (i : Fin n) : majB i * majA i = -ex i := by
  rw [majB,majA,string_mul_of_mem (by simp),zed_sq,one_mul,← insert_Iio,
    mask_insert _ (by simp),mul_assoc,mask_sq,mul_one]

theorem ab_eq (i : Fin n) : majA i * majB i = ex i := by
  rw [ab_anti,ba_eq,neg_neg]

theorem ba_next {i j : Fin n} (h : i.val + 1 = j.val) :
    majB i * majA j = zed i * zed j := by
  have he : Iio j = Iic i := by ext k; simp; omega
  rw [majB,majA,string_mul_of_not (by simp;omega),he,mask_sq,mul_one]

theorem ba_seam {i j : Fin n} (hi : i.val + 1 = n) (hj : j.val = 0) :
    majB i * majA j = -(zed i * zed j * parity (Fin n)) := by
  have he : Iio j = ∅ := by ext k; simp; omega
  have ht : Iic i = univ := by ext k; simp; omega
  rw [majB,majA,ht,he,string_mul_of_mem (mem_univ j),mask_empty,mul_one,parity]

/-- One-particle shift, with the sign chosen at the cut. -/
def phase (s : ℝ) (i : Fin n) := if i.val+1 = n then s else 1

variable [NeZero n]

def next (i : Fin n) := i + 1
def ringH (n : ℕ) [NeZero n] := ising (@next n _)

theorem next_val (i : Fin n) :
    (next i).val = if i.val+1 = n then 0 else i.val+1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [next,Fin.val_add_one]
    split <;> split <;> simp_all [Fin.ext_iff]

def free (n : ℕ) [NeZero n] (s : ℝ) : Mat (Fin n) :=
  ∑ i, majB i * (majA i - phase s i • majA (next i))

theorem free_on {s : ℝ} (hs : s*s = 1) (v : Vec (Fin n)) (h : parity (Fin n) *ᵥ v = (-s) • v) :
    free n s *ᵥ v = ringH n *ᵥ v := by
  rw [free,ringH,ising,neg_mulVec,sum_mulVec,sum_mulVec,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sub,Matrix.mul_smul,ba_eq]
  by_cases hi : i.val+1 = n
  · have hj : (next i).val = 0 := by rw [next_val,ite_eq_left hi]
    rw [ba_seam hi hj,phase,ite_eq_left hi,sub_mulVec,neg_mulVec,smul_mulVec,neg_mulVec,
      ← mulVec_mulVec,h,mulVec_smul,add_mulVec,smul_neg,smul_smul,mul_neg,hs]
    simp only [neg_smul,one_smul];abel
  have hj : i.val + 1 = (next i).val := by rw [next_val,ite_eq_right hi]
  rw [ba_next hj,phase,ite_eq_right hi,one_smul,sub_mulVec,neg_mulVec,add_mulVec]
  abel

end Cycles.Spin
