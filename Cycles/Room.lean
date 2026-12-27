module

public import Cycles.Flow
public import Cycles.Transfer

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

abbrev Room (w : Labels L) (N : ℕ) (η : Word L) := Seats (liftSpin w η) N
abbrev Hall (w : Labels L) (N : ℕ) := (η : Word L) × Room w N η

def pop (w : Labels L) := number (liftSpin w (fun _ => true))
def Fits (w : Labels L) (N : ℕ) := pop w = N

theorem size_full (η : Word L) (h : Fits w N) : number (liftSpin w η) = N := by
  rw [← (show pop w = N from h),pop]
  apply (Nat.cast_injective (R := ℤ))
  rw [number_charge,number_charge,lift_charge,lift_charge]

theorem occ (w : Labels L) (η : Word L) (x : Site L) :
    2 ≤ ((liftSpin w η).n x).val := by
  have h := fill_fits w η x
  simp only [liftSpin];omega

theorem has (w : Labels L) (η : Word L) (x : Site L) :
    0 < ((liftSpin w η).n x).val := lt_of_lt_of_le (by decide) (occ w η x)

theorem Fits.bounds (h : Fits w N) : 2*volume L ≤ N ∧ N ≤ 21*volume L := by
  rw [← (show pop w = N from h),pop,number]
  constructor
  · simpa only [sum_const,card_univ,card_site,smul_eq_mul,mul_comm] using sum_le_sum (s := univ) (fun x _ => occ w (fun _ => true) x)
  simpa only [sum_const,card_univ,card_site,smul_eq_mul,mul_comm] using sum_le_sum (s := univ) (fun x _ =>
    show ((liftSpin w (fun _ => true)).n x).val ≤ 21 by omega)

theorem Fits.two (h : Fits w N) : 2 ≤ N := by
  have := vol_pos L
  have := h.bounds.1
  omega

def named (x : Hall w N) : Named L N := ⟨liftSpin w x.1, x.2⟩

theorem named_inj : Function.Injective (named (w := w) (N := N)) := by
  rintro ⟨η,X⟩ ⟨ξ,Y⟩ h
  have he : η = ξ := congrArg (fun z => z.1.spin) h
  subst ξ
  have hu : X = Y := Subtype.ext (congrArg (fun z => z.2.val) h)
  rw [hu]

def rename (w : Labels L) (N : ℕ) : Swap.Action N (Hall w N) where
  act x p := ⟨x.1,permute x.2 p⟩
  one _ := rfl
  mul _ _ _ := rfl

theorem named_act (x : Hall w N) (p : Perm N) :
    named ((rename w N).act x p) = relabel (named x) p := rfl

theorem reach {x : Hall w N} {y : Named L N} {j : Ticket L N}
    (h : rate (named x) y j ≠ 0) : ∃ z : Hall w N, named z = y := by
  cases j with
  | none =>
    by_cases he : named x = y
    · exact ⟨_,he⟩
    simp [rate,he] at h
  | some z =>
    rcases z with ⟨b,i⟩
    have ht : moves (named x) y b i := by
      by_contra hn
      simp [rate,hn] at h
    have he := (complete_hops w x.1 b).unique ht.1
    rcases y with ⟨s,Y⟩
    change liftSpin w (flip x.1 b) = s at he
    subst s
    exact ⟨⟨_,Y⟩,rfl⟩

def phase (a : Bool) (d : Fin N → ℝ) (x : Named L N) (j : Ticket L N) : ℝ :=
  ∑ i, d i * (jump a x j i:ℝ)

def kick (a : Bool) (d : Fin N → ℝ) (η : Word L) (b : Bit L) : Fin N → ℝ :=
  if b.1.2 = a then (if g η b.1 = 0 then d else -d) else 0

theorem kick_apply (a : Bool) (d : Fin N → ℝ) (x : Named L N) (b : Bit L) (i : Fin N) :
    phase a d x (some (b,i)) = kick a d x.1.spin b i := by
  rw [phase,sum_eq_single i]
  · by_cases ha : b.1.2 = a
    · rcases g_cases x.1.spin b.1 with he|he <;> norm_num [jump,kick,ha,he]
    simp [kick,jump,ha]
  · intro j _ hj;simp [jump,hj]
  simp

theorem kick_zero (a : Bool) (η : Word L) (b : Bit L) : kick a (0 : Fin N → ℝ) η b = 0 := by
  simp [kick]

def portion (v : Hall w N → ℝ) (η : Word L) (X : Room w N η) := v ⟨η,X⟩

def part (v : Hall w N → ℝ) (a : Bool) (d : Fin N → ℝ) (η : Word L) (b : Bit L) :=
  step b (portion v η) (portion v (flip η b)) (kick a d η b)

theorem part_nn (v : Hall w N → ℝ) (a : Bool) (d : Fin N → ℝ) (η : Word L) (b : Bit L) :
    0 ≤ part v a d η b := step_nn _ _ _ _

theorem part_edge (v : Hall w N → ℝ) (a : Bool) (d : Fin N → ℝ) (η : Word L)
    (b : Bit L) :
    flow (portion v η) (if b.1.2 = a then d else 0) b.1.1 (tip b.1) ≤ 1764 * part v a d η b := by
  have hh := two_step (portion v η) (portion v (flip η b)) (kick a d η b) (complete_hops w η b)
  unfold part flow
  by_cases he : g η b.1 = 0
  · simpa only [dep,arr,show (liftSpin w η).spin = η from rfl,kick,he,↓reduceIte] using hh
  simp only [dep,arr,show (liftSpin w η).spin = η from rfl,kick,ite_eq_right he] at hh ⊢
  refine le_trans (le_of_eq (sum_congr rfl fun X _ => ?_)) hh
  rw [reverse];split <;> simp

end Cycles.Mark
