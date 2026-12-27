module

public import Cycles.OneMom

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

abbrev Multi (n q : ℕ) := Fin q → Space (Fin n)

def moment (u : Vec (Fin n)) (U : Mat (Fin n)) (d : Vec (Fin n))
    (i j : Fin n) (q k : ℕ) :=
  ∑ x : Multi n q, (∏ a, (zed i *ᵥ u) ⬝ᵥ U.col (x a)) *
    (∏ a, (zed j *ᵥ u) ⬝ᵥ U.col (x a)) * (∑ a, (d (x a) - base n))^k

omit [NeZero n] in
theorem moment_zero (u : Vec (Fin n)) (U : Mat (Fin n)) (d : Vec (Fin n))
    (i j : Fin n) (k : ℕ) : moment u U d i j 0 k = (0:ℝ)^k := by
  simp [moment,Multi]

omit [NeZero n] in
theorem moment_succ (u : Vec (Fin n)) (U : Mat (Fin n)) (d : Vec (Fin n))
    (i j : Fin n) (q k : ℕ) : moment u U d i j (q+1) k =
      ∑ l ∈ range (k+1), (k.choose l:ℝ) * oneMom u U d i j l * moment u U d i j q (k-l) := by
  unfold moment oneMom
  let e : Space (Fin n) × Multi n q ≃ Multi n (q+1) := Fin.consEquiv (fun _ => Space (Fin n))
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,
    Fin.cons_succ,add_pow,Finset.mul_sum,Finset.sum_mul]
  conv_lhs => arg 2;ext x;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem moment_shift (hu : Ground n u) (hf : Frame (ringH n) U d)
    (i j a : Fin n) (q k : ℕ) : moment u U d (i+a) (j+a) q k = moment u U d i j q k := by
  induction q generalizing k with
  | zero => rw [moment_zero,moment_zero]
  | succ q ih =>
    rw [moment_succ,moment_succ]
    exact sum_congr rfl fun l _ => by rw [oneMom_shift hu hf,ih]

theorem moment_outside (hu : Ground n u) (hf : Frame (ringH n) U d)
    (hl : k ≤ b) (hr : b+k < n) (ho : Odd k) (hj : Outside b k j) (q : ℕ) :
    moment u U d (↑b) j q k = 0 := by
  induction q generalizing k with
  | zero => rw [moment_zero,zero_pow ho.pos.ne']
  | succ q ih =>
    rw [moment_succ]
    refine sum_eq_zero fun l hl' => ?_
    have h := mem_range.mp hl'
    rcases Nat.even_or_odd l with h'|h'
    · have h₁ := (Nat.odd_sub (by omega : l ≤ k)).mpr (iff_of_true ho h')
      rw [ih (by omega) (by omega) h₁ (by unfold Outside at *;omega),mul_zero]
    rw [oneMom_zero hu hf (by omega) (by omega) h' (by unfold Outside at *;omega),
      mul_zero,zero_mul]

theorem moment_limit (hl : k ≤ b) (j q : ℕ) :
    HasLimit (fun L => moment (vacuum L) (modes L) (values L) (↑b) (↑j) q k) := by
  induction q generalizing k with
  | zero => simp only [moment_zero];exact HasLimit.const _
  | succ q ih =>
    simp only [moment_succ]
    refine HasLimit.finite fun l h => ?_
    have hh := mem_range.mp h
    exact ((HasLimit.const _).mul (oneMom_limit (by omega) _)).mul (ih (by omega))

end Cycles.Optic
