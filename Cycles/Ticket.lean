module

public import Cycles.Route
public import Cycles.Weight

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank Matrix
variable {L N k : ℕ} {s t : State L} {b : Bit L} {x y : Named L N} {i : Fin N}

def driver (L : ℕ) : Matrix (State L) (State L) ℝ :=
  Matrix.of fun s t => (if s = t then shift L + zz s.spin else 0) +
    ∑ b : Bit L, if Hop s t b then 1 else 0

def lifted (L N : ℕ) : Matrix (Named L N) (Named L N) ℝ :=
  Matrix.of fun x y => ∑ j, rate x y j

theorem shift_card (L : ℕ) : shift L = Fintype.card (Bit L) := by
  rw [shift,card_Bit]; push_cast; rfl

theorem zz_bound (η : Word L) : |zz η| ≤ shift L := by
  rw [shift_card]
  have he (b : Bool) : |(zsign b:ℝ)| = 1 := by cases b <;> norm_num [zsign]
  simpa only [zz,abs_mul,he,mul_one,sum_const,card_univ,nsmul_eq_mul] using
    (abs_sum_le_sum_abs (fun b : Bit L => (zsign (η b):ℝ)*zsign (η (along b))) univ)

theorem waiting (η : Word L) : 0 ≤ shift L + zz η := by
  linarith [abs_le.mp (zz_bound η)]

theorem rate_nonneg (x y : Named L N) (c : Ticket L N) : 0 ≤ rate x y c := by
  cases c with
  | none => simp only [rate]; split <;> first | exact waiting _ | exact le_rfl
  | some z => rcases z with ⟨b,i⟩;simp only [rate]; split <;> positivity

theorem steps_nonneg (x : Named L N) (w : Trail L N k) : 0 ≤ steps x w := by
  induction k generalizing x with
  | zero => simp [steps]
  | succ k ih =>
    rw [steps]
    exact mul_nonneg (rate_nonneg _ _ _) (ih _ _)

theorem closed_nonneg (x : Named L N) (π : Perm N) (w : Trail L N k) :
    0 ≤ closed x π w := by
  unfold closed
  split
  · exact steps_nonneg _ _
  · exact le_rfl

theorem driver_nonneg (s t : State L) : 0 ≤ driver L s t := by
  refine add_nonneg ?_ (sum_nonneg fun _ _ => by split <;> norm_num)
  split
  · exact waiting _
  · exact le_rfl

theorem lifted_nonneg (x y : Named L N) : 0 ≤ lifted L N x y :=
  sum_nonneg fun _ _ => rate_nonneg _ _ _

theorem sum_depart (X : Seats s N) (t : State L) (b : Bit L) :
    (∑ i, ∑ Y : Seats t N, rate ⟨s,X⟩ ⟨t,Y⟩ (some (b,i))) =
      if Hop s t b then 1 else 0 := by
  by_cases h : Hop s t b
  · have hn : ((s.n (dep s b)).val:ℝ) ≠ 0 := by exact_mod_cast (departure h).ne'
    have hc : (∑ i, ∑ Y : Seats t N,
        if moves ⟨s,X⟩ ⟨t,Y⟩ b i then (1:ℝ) else 0) = (s.n (dep s b)).val := by
      exact_mod_cast route_count X h
    rw [ite_eq_left h,← mul_inv_cancel₀ hn]
    conv_rhs => lhs; rw [← hc]
    simp only [sum_mul,ite_mul,one_mul,zero_mul,rate]
  simp [rate,moves,h]

theorem sum_row (X : Seats s N) (t : State L) :
    ∑ Y : Seats t N, lifted L N ⟨s,X⟩ ⟨t,Y⟩ = driver L s t := by
  simp only [lifted,driver,Matrix.of_apply,Fintype.sum_option,Fintype.sum_prod_type (α₁ := Bit L) (α₂ := Fin N),
    sum_add_distrib]
  congr 1
  · by_cases he : s = t
    · subst t
      simp [rate]
    · have hn (Y : Seats t N) : (⟨s,X⟩ : Named L N) ≠ ⟨t,Y⟩ :=
        fun h => he (congrArg Sigma.fst h)
      simp [rate,hn,he]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm,sum_depart]

theorem row_pow (X : Seats s N) (t : State L) (k : ℕ) :
    ∑ Y : Seats t N, (lifted L N ^ k) ⟨s,X⟩ ⟨t,Y⟩ = (driver L ^ k) s t := by
  induction k generalizing s with
  | zero =>
    by_cases he : s = t
    · subst t; simp [Matrix.one_apply]
    · have hn (Y : Seats t N) : (⟨s,X⟩ : Named L N) ≠ ⟨t,Y⟩ :=
        fun h => he (congrArg Sigma.fst h)
      simp [hn,he]
  | succ k ih =>
    simp only [pow_succ',Matrix.mul_apply]
    rw [sum_comm,Fintype.sum_sigma]
    refine sum_congr rfl fun u _ => ?_
    simp only [← mul_sum,ih,← sum_mul,sum_row]

end Cycles.Path
