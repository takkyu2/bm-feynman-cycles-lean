module

public import Cycles.SpaceTime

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

def repair (n : ℕ) [NeZero n] : Mat (Fin n) :=
  (1/2:ℝ) • (1 - parity (Fin n) + ex 0 + ex 0*parity (Fin n))

def fShift (n : ℕ) [NeZero n] := repair n * shift 1

omit [NeZero n] in
theorem shift_parity (i : Fin n) : shift i * P = P * shift i := by
  apply mulVec_injective;funext f x;simp [← mulVec_mulVec,parity,shift_vec,rev]
  congr 1;funext j;simp [rev]

theorem repair_odd (h : P *ᵥ v = -v) : repair n *ᵥ v = v := by
  rw [repair,smul_mulVec,add_mulVec,add_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec,
    h,mulVec_neg]
  module

theorem f_odd (h : P *ᵥ v = -v) : fShift n *ᵥ v = S *ᵥ v := by
  rw [fShift,← mulVec_mulVec];apply repair_odd
  rw [mulVec_mulVec,← shift_parity,← mulVec_mulVec,h,mulVec_neg]

theorem repair_ex (i : Fin n) : repair n * ex i = ex i * repair n := by
  have hp : P*ex i = ex i*P := mm_comm _ _
  have hx : X₀*ex i = ex i*X₀ := mm_comm _ _
  rw [repair,Matrix.smul_mul,Matrix.mul_smul,add_mul,add_mul,sub_mul,mul_add,mul_add,
    mul_sub,mul_one,one_mul,hp,hx,mul_assoc,hp,← mul_assoc,hx,mul_assoc]

theorem pxx (A : Mat (Fin n)) : P * (X₀*A) = X₀*(P*A) := by
  rw [← mul_assoc,show P*X₀ = X₀*P from mm_comm _ _,mul_assoc]

theorem xxx (A : Mat (Fin n)) : X₀*(X₀*A) = A := by
  rw [← mul_assoc,show X₀*X₀ = 1 from mask_sq _,one_mul]

theorem repair_inv : (repair n)ᵀ * repair n = 1 := by
  have hp : P*X₀ = X₀*P := mm_comm _ _
  have hx : X₀*X₀ = 1 := mask_sq _
  have hh : P*P = 1 := mask_sq _
  have ht : Pᵀ = P := mask_t _
  rw [repair,transpose_smul,transpose_add,transpose_add,transpose_sub,transpose_one,
    transpose_mul,ht,ex_t,hp,Matrix.smul_mul,Matrix.mul_smul]
  simp only [mul_add,add_mul,mul_sub,sub_mul,one_mul,mul_one,mul_assoc,hp,hh,hx,pxx,xxx]
  ext a b
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply]
  ring

theorem f_orthogonal (n : ℕ) [NeZero n] : (fShift n)ᵀ * fShift n = 1 := by
  rw [fShift,transpose_mul,mul_assoc,← mul_assoc (repair n)ᵀ,repair_inv,one_mul,shift_t,
    ← shift_add,neg_add_cancel,shift_zero]

omit [NeZero n] in
theorem anti_parity (i : Fin n) : P * majA i = -(majA i * P) := by
  rw [parity,majA,stringOp,← mul_assoc,zm_anti _ _ (mem_univ _),neg_mul,mul_assoc,mm_comm,
    ← mul_assoc]

theorem cut_phase (i : Fin n) :
    X₀ * majA i = if i = 0 then -(majA i * X₀) else majA i * X₀ := by
  rw [majA,stringOp,← mul_assoc]
  split
  · rename_i h;subst i
    rw [ex,zm_anti _ _ (by simp),neg_mul,mul_assoc,mm_comm,← mul_assoc]
  rename_i h
  rw [ex,zm_comm _ _ (by simp [h]),mul_assoc,mm_comm,← mul_assoc]

theorem repair_interior (hi : i ≠ 0) : repair n * majA i * X₀ = majA i * repair n := by
  have hp : P*X₀ = X₀*P := mm_comm _ _
  have hx : X₀*X₀ = 1 := mask_sq _
  have ha := (cut_phase i).trans (ite_eq_right hi)
  rw [repair,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
  have hp' (A : Mat (Fin n)) (j : Fin n) :
      P*(majA j*A) = -(majA j*(P*A)) := by rw [← mul_assoc,anti_parity,neg_mul,mul_assoc]
  simp only [mul_add,add_mul,mul_sub,sub_mul,one_mul,mul_one,mul_assoc,hp',xxx,← mul_assoc X₀ (majA _),ha,
    hp,hx,mul_neg]
  abel_nf

theorem repair_seam : repair n * majA 0 * X₀ * P = majA 0 * repair n := by
  have hp : P*X₀ = X₀*P := mm_comm _ _
  have hx : X₀*X₀ = 1 := mask_sq _
  have hh : P*P = 1 := mask_sq _
  have ha := (cut_phase (0:Fin n)).trans (ite_eq_left rfl)
  rw [repair,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
  have hp' (A : Mat (Fin n)) (j : Fin n) :
      P*(majA j*A) = -(majA j*(P*A)) := by rw [← mul_assoc,anti_parity,neg_mul,mul_assoc]
  simp only [mul_add,add_mul,mul_sub,sub_mul,one_mul,mul_one,mul_assoc,hp',xxx,← mul_assoc X₀ (majA _),ha,
    hp,hx,hh,neg_mul,mul_neg]
  abel_nf

end Cycles.Spin
