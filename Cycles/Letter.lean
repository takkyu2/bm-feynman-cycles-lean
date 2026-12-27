module

public import Cycles.Infinity

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

abbrev Letter := Bool × ℕ

def fieldOp (n : ℕ) [NeZero n] (a : Letter) : Mat (Fin n) :=
  if a.1 then majB (↑a.2) else majA (↑a.2)

def drain (n : ℕ) [NeZero n] (a : Letter) : Mat (Fin n) :=
  if a.1 then -lowerOp (anti n) (↑a.2) else
  ∑ i, anti n i (↑a.2) • lowerOp (anti n) i

def delta (n : ℕ) [NeZero n] (x y : ℕ) : ℝ :=
  if (↑x : Fin n) = ↑y then 2 else 0

def pairOp (n : ℕ) [NeZero n] (a b : Letter) :=
  if a.1 then
    if b.1 then -delta n a.2 b.2 else -(2*anti n (↑a.2) (↑b.2))
  else
    if b.1 then 2*anti n (↑b.2) (↑a.2) else delta n a.2 b.2

theorem drain_zero (hu : Ground n u) (a : Letter) : drain n a *ᵥ u = 0 := by
  unfold drain;split <;> simp only [neg_mulVec,sum_mulVec,smul_mulVec,lower_kill hu,
    smul_zero,sum_const_zero,neg_zero]

theorem drain_left (hu : Ground n u) (a : Letter) :
    (drain n a)ᵀ *ᵥ u = (2:ℝ) • ((fieldOp n a)ᵀ *ᵥ u) := by
  unfold drain fieldOp
  split
  · rw [transpose_neg,neg_mulVec,adj_raise (lower_kill hu _),majB_t,neg_mulVec,smul_neg]
  simp only [transpose_sum,transpose_smul,sum_mulVec,smul_mulVec,adj_raise (lower_kill hu _),
    majA_t,smul_comm (anti n _ _) (2:ℝ),← Finset.smul_sum]
  congr 1
  have h := congrArg (fun A => A *ᵥ u) (rot_inv (anti_orthogonal n) (↑a.2))
  simpa only [sum_mulVec,smul_mulVec,hu.2.2.2.2.1] using h

theorem drain_cross (a b : Letter) :
    drain n a * fieldOp n b + fieldOp n b * drain n a = pairOp n a b • (1:Mat (Fin n)) := by
  unfold drain fieldOp pairOp delta
  split
  · split
    · rw [neg_mul,mul_neg,← neg_add,lower_b]
      split <;> simp
    rw [neg_mul,mul_neg,← neg_add,lower_a,neg_smul]
  split
  · simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      ← sum_add_distrib,← smul_add,lower_b,smul_ite,smul_zero,sum_ite_eq',mem_univ,
      ite_true,smul_smul,mul_comm (2:ℝ)]
  have hh := mul_eq_one_comm.mp (anti_orthogonal n)
  have he := congrFun (congrFun hh (↑a.2)) (↑b.2)
  simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] at he
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_add_distrib,← smul_add,lower_a,smul_smul,mul_left_comm _ (2:ℝ),
    ← sum_smul]
  rw [← Finset.mul_sum,he]
  split <;> simp

theorem delta_limit (x y : ℕ) : HasLimit (fun L => delta (L+5) x y) := by
  refine (HasLimit.const (if x=y then 2 else 0)).transfer ?_
  filter_upwards [eventually_ge_atTop x,eventually_ge_atTop y] with L hx hy
  rw [delta,Fin.natCast_eq_mk (by omega : x < L+5),Fin.natCast_eq_mk (by omega : y < L+5)]
  simp only [Fin.ext_iff]

theorem pair_limit (a b : Letter) : HasLimit (fun L => pairOp (L+5) a b) := by
  unfold pairOp
  by_cases ha : a.1 <;> by_cases hb : b.1 <;> simp only [ha,hb,ite_true]
  · exact (delta_limit _ _).neg
  · exact ((HasLimit.const _).mul (anti_limit _ _)).neg
  · exact (HasLimit.const _).mul (anti_limit _ _)
  exact delta_limit _ _

end Cycles.Optic
