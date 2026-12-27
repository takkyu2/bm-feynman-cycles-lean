module

public import Cycles.Statement

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix
abbrev Space (α : Type) := α → Bool
abbrev Vec (α : Type) := Space α → ℝ
abbrev Mat (α : Type) := Matrix (Space α) (Space α) ℝ

def sign (b : Bool) : ℝ := (zsign b:ℝ)
@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign,zsign]
@[simp] theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign,zsign]
@[simp] theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign,zsign]

variable {α : Type} [DecidableEq α]

def rev (S : Finset α) (x : Space α) : Space α := fun i => if i ∈ S then !(x i) else x i
def turn (i : α) := rev {i}

@[simp] theorem rev_rev (S : Finset α) (x : Space α) : rev S (rev S x) = x := by
  funext i;by_cases h : i ∈ S <;> simp [rev,h]

theorem rev_comm (S T : Finset α) (x : Space α) : rev S (rev T x) = rev T (rev S x) := by
  funext i;by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [rev,h,k]

theorem rev_insert (S : Finset α) {i : α} (h : i ∉ S) (x : Space α) :
    rev (insert i S) x = rev S (turn i x) := by
  funext j;by_cases hj : j = i
  · subst j;simp [turn,rev,h]
  simp [turn,rev,hj]

@[simp] theorem rev_empty (x : Space α) : rev ∅ x = x := by ext; simp [rev]

theorem turn_eq (i : α) (x : Space α) : turn i x = Function.update x i (!(x i)) := by
  funext j; by_cases h : j = i <;> simp [turn,rev,h]

@[simp] theorem turn_turn (i : α) (x : Space α) : turn i (turn i x) = x := rev_rev _ _

theorem turn_comm (i j : α) (x : Space α) : turn i (turn j x) = turn j (turn i x) := rev_comm _ _ _

def zed [Fintype α] (i : α) : Mat α := diagonal (fun x => sign (x i))
def mask [Fintype α] (S : Finset α) : Mat α := Matrix.of fun x y => if rev S x = y then 1 else 0

variable [Fintype α]

def ex (i : α) : Mat α := mask {i}
def parity (α : Type) [Fintype α] [DecidableEq α] : Mat α := mask univ

@[simp] theorem mask_vec (S : Finset α) (f : Vec α) (x : Space α) :
    (mask S *ᵥ f) x = f (rev S x) := by simp [mask,mulVec,dotProduct,ite_mul]

@[simp] theorem ex_vec (i : α) (f : Vec α) (x : Space α) :
    (ex i *ᵥ f) x = f (turn i x) := mask_vec _ _ _

@[simp] theorem zed_vec (i : α) (f : Vec α) (x : Space α) :
    (zed i *ᵥ f) x = sign (x i) * f x := by rw [zed,mulVec_diagonal]

@[simp] theorem mask_empty : mask (∅ : Finset α) = 1 := by
  apply mulVec_injective; funext v x; simp

@[simp] theorem mask_sq (S : Finset α) : mask S * mask S = 1 := by
  apply mulVec_injective; funext v x; simp [← mulVec_mulVec]

theorem mask_insert (S : Finset α) {i : α} (h : i ∉ S) :
    mask (insert i S) = ex i * mask S := by
  apply mulVec_injective;funext v x; simp [← mulVec_mulVec,rev_insert S h]

@[simp] theorem mask_t (S : Finset α) : (mask S)ᵀ = mask S := by
  ext x y
  have he : rev S y = x ↔ rev S x = y := ⟨fun h => h ▸ rev_rev _ _,fun h => h ▸ rev_rev _ _⟩
  simp [mask,he]

omit [DecidableEq α] in
@[simp] theorem zed_t (i : α) : (zed i)ᵀ = zed i := by simp [zed]
@[simp] theorem ex_t (i : α) : (ex i)ᵀ = ex i := mask_t _

@[simp] theorem zed_sq (i : α) : zed i * zed i = 1 := by
  apply mulVec_injective;funext v x; simp [← mulVec_mulVec,← mul_assoc]

theorem zz_comm (i j : α) : zed i * zed j = zed j * zed i := by
  apply mulVec_injective;funext v x; simp [← mulVec_mulVec,mul_left_comm]

theorem mm_comm (S T : Finset α) : mask S * mask T = mask T * mask S := by
  apply mulVec_injective;funext v x; simp [← mulVec_mulVec,rev_comm T S]

theorem zm_comm (i : α) (S : Finset α) (h : i ∉ S) : mask S * zed i = zed i * mask S := by
  apply mulVec_injective;funext v x; simp [← mulVec_mulVec,rev,h]

theorem zm_anti (i : α) (S : Finset α) (h : i ∈ S) : mask S * zed i = -(zed i * mask S) := by
  apply mulVec_injective;funext v x; simp [neg_mulVec,← mulVec_mulVec,rev,h]

end Cycles.Spin
