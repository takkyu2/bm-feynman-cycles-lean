module

public import Cycles.Letter

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

def string (n : ℕ) [NeZero n] : List Letter → Mat (Fin n)
  | [] => 1
  | a::w => fieldOp n a * string n w

theorem string_append (p q : List Letter) :
    string n (p++q) = string n p * string n q := by
  induction p with
  | nil => simp [string]
  | cons a p ih => rw [List.cons_append,string,ih,string,mul_assoc]

def expect (L : ℕ) (A : Mat (Fin (L+5))) := vacuum L ⬝ᵥ A *ᵥ vacuum L

abbrev Family := (L : ℕ) → Mat (Fin (L+5))
def converges (A : Family) := HasLimit (fun L => expect L (A L))

theorem pass (a : Letter) (p q : List Letter)
    (ih : ∀ w : List Letter, w.length < p.length + q.length + 1 →
      converges (fun L => string (L+5) w)) :
    converges (fun L => string (L+5) p * drain (L+5) a * string (L+5) q) := by
  induction q generalizing p with
  | nil =>
    apply (HasLimit.const 0).cong
    intro L
    dsimp only
    rw [string,mul_one,expect,← mulVec_mulVec,drain_zero (ground L),mulVec_zero,dotProduct_zero]
  | cons b q ihq =>
    have h := ih (p++q) (by simp)
    have h' := ihq (p++[b]) (by
      intro w hw;apply ih w;simp only [List.length_append,List.length_cons,List.length_nil] at *;omega)
    refine ((HasLimit.mul (pair_limit a b) h).sub h').cong ?_
    intro L
    dsimp only
    have he := eq_sub_of_add_eq (drain_cross (n:=L+5) a b)
    rw [string_append,string_append,string,string,string,mul_one,
      mul_assoc (string _ p) (drain _ _),← mul_assoc (drain _ _),he]
    simp only [expect,sub_mul,Matrix.smul_mul,one_mul,mul_sub,Matrix.mul_smul,sub_mulVec,
      smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_assoc]

theorem string_limit (w : List Letter) : converges (fun L => string (L+5) w) := by
  suffices h : ∀ r : ℕ, ∀ l : List Letter, l.length ≤ r →
      converges (fun L => string (L+5) l) from h _ w le_rfl
  intro r
  induction r with
  | zero =>
    intro l hl
    have he := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    subst l
    apply (HasLimit.const 1).cong
    intro L;dsimp only;rw [expect,string,one_mulVec,(ground L).2.1]
  | succ r ih =>
    intro l hl
    cases l with
    | nil => exact ih _ (Nat.zero_le _)
    | cons a w =>
      have hp := pass a [] w (by
        intro q h;apply ih q;simp only [List.length_nil,List.length_cons] at h hl;omega)
      refine (HasLimit.mul (HasLimit.const (1/2)) hp).cong ?_
      intro L
      dsimp only
      rw [expect,expect,string,one_mul,string,← mulVec_mulVec,← mulVec_mulVec,
        move,drain_left (ground L),smul_dotProduct,smul_eq_mul,← move]
      ring

end Cycles.Optic
