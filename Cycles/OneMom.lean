module

public import Cycles.Cost

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

variable {A C : Mat (Fin n)} {r b : ℕ} {w : ℝ}

def oneMom (u : Vec (Fin n)) (U : Mat (Fin n)) (d : Vec (Fin n)) (i j : Fin n) (k : ℕ) :=
  ∑ x, ((zed i *ᵥ u) ⬝ᵥ U.col x) * ((zed j *ᵥ u) ⬝ᵥ U.col x) * (d x - base n)^k

theorem nested_coeff (hu : Ground n u) (hf : Frame (ringH n) U d) (i : Fin n)
    (x : Space (Fin n)) (k : ℕ) :
    (nested i k *ᵥ u) ⬝ᵥ U.col x = ((zed i *ᵥ u) ⬝ᵥ U.col x) * (d x - base n)^k := by
  induction k with
  | zero => rw [nested,pow_zero,mul_one]
  | succ k ih =>
    have h := move (ringH n) (nested i k *ᵥ u) (U.col x)
    rw [hu.gap.1,hf.eigen,dotProduct_smul,smul_eq_mul] at h
    rw [nested,bracket,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,hu.gap.2.2.1,
      mulVec_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul,← h,ih,pow_succ]
    ring

theorem oneMom_eq (hu : Ground n u) (hf : Frame (ringH n) U d) (i j : Fin n) (k : ℕ) :
    oneMom u U d i j k = (zed j *ᵥ u) ⬝ᵥ nested i k *ᵥ u := by
  have hh := hf.expand (nested i k *ᵥ u)
  conv_rhs => arg 2;rw [← hh]
  rw [dotProduct_sum]
  refine sum_congr rfl fun x _ => ?_
  change _ = (zed j *ᵥ u) ⬝ᵥ ((U.col x ⬝ᵥ (nested i k *ᵥ u)) • U.col x)
  rw [dotProduct_smul,smul_eq_mul,dotProduct_comm (U.col x),nested_coeff hu hf]
  ring

theorem nested_transpose (i : Fin n) (k : ℕ) :
    (nested i k)ᵀ = (-1:ℝ)^k • nested i k := by
  induction k with
  | zero => rw [nested,zed_t,pow_zero,one_smul]
  | succ k ih =>
    have he : (ringH n)ᵀ = ringH n := ising_sym _
    rw [nested,bracket,transpose_sub,transpose_mul,transpose_mul,he,ih,Matrix.smul_mul,
      Matrix.mul_smul,← smul_sub,pow_succ,mul_neg_one,neg_smul,← smul_neg,neg_sub]

theorem oneMom_zero (hu : Ground n u) (hf : Frame (ringH n) U d)
    (hl : k ≤ b) (hr : b+k < n) (ho : Odd k) (hj : Outside b k j) :
    oneMom u U d (↑b) j k = 0 := by
  have he := (nested_support hl hr j hj).1
  rw [oneMom_eq hu hf]
  have h := move (nested (↑b) k) (zed j *ᵥ u) u
  rw [nested_transpose,ho.neg_one_pow,neg_smul,one_smul,neg_mulVec,neg_dotProduct,
    mulVec_mulVec,he.eq,← mulVec_mulVec,dotProduct_comm _ u,move (zed j),zed_t] at h
  linarith only [h]

theorem oneMom_bound (hu : Ground n u) (hf : Frame (ringH n) U d)
    (hl : k ≤ b) (hr : b+k < n) (j : Fin n) :
    |oneMom u U d (↑b) j k| ≤ 8^k * k.factorial := by
  rw [oneMom_eq hu hf]
  exact nested_cost hl hr _ _ (by rw [move,zed_t,mulVec_mulVec,zed_sq,one_mulVec,hu.2.1]) hu.2.1

theorem oneMom_limit (hl : k ≤ b) (j : ℕ) :
    HasLimit (fun L => oneMom (vacuum L) (modes L) (values L) (↑b) (↑j) k) := by
  refine (built_expect hl j).cong ?_
  intro L;exact (oneMom_eq (ground L) (frame L) _ _ _).symm

theorem nested_shift (i a : Fin n) (k : ℕ) :
    shift a * nested i k = nested (i+a) k * shift a := by
  induction k with
  | zero => exact shift_z _ _
  | succ k ih =>
    rw [nested,nested,bracket,bracket,mul_sub,sub_mul,← mul_assoc,shift_h,
      mul_assoc,ih,← mul_assoc,← mul_assoc,ih]
    simp only [mul_assoc,shift_h]

theorem oneMom_shift (hu : Ground n u) (hf : Frame (ringH n) U d)
    (i j a : Fin n) (k : ℕ) : oneMom u U d (i+a) (j+a) k = oneMom u U d i j k := by
  rw [oneMom_eq hu hf,oneMom_eq hu hf,← shift_dot a (zed j *ᵥ u),hu.shifted,
    mulVec_mulVec u (shift a) (nested i k),nested_shift,← mulVec_mulVec,hu.fixed]

end Cycles.Optic
