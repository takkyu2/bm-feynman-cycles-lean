module

public import Cycles.Series
public import Cycles.Gauge
public import Cycles.Window

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank
variable {L N k : ℕ} {x y : Named L N} {c : Ticket L N} {w : Trail L N k}
  {π : Perm N}

def coord (a : Bool) (z : Site L) : Coord L := if a then z.2 else z.1

theorem coord_tip (a : Bool) (e : Edge L) :
    coord a (tip e) - coord a e.1 = if e.2 = a then 1 else 0 := by
  rcases e with ⟨p,b⟩
  cases a <;> cases b <;> simp [coord,tip,axis]

theorem step_coord (a : Bool) (h : rate x y c ≠ 0) (j : Fin N) :
    coord a (y.2.val j) - coord a (x.2.val j) = (jump a x c j : Coord L) := by
  cases c with
  | none =>
    by_cases he : x = y
    · subst y; simp [jump]
    · simp [rate,he] at h
  | some c =>
    obtain ⟨b,i⟩ := c
    by_cases hm : moves x y b i
    · rw [hm.2.2]
      by_cases hj : j = i
      · subst j
        rw [Function.update_self,hm.2.1]
        have he := coord_tip a b.1
        rcases g_cases x.1.spin b.1 with hg|hg <;> by_cases hb : b.1.2 = a <;>
          norm_num [arr,dep,jump,hg,hb] at he ⊢ <;> first | exact he | rw [← neg_sub,he]
        simp
      · simp [jump,hj]
    simp [rate,hm] at h

theorem step_flux (a : Bool) (h : rate x y c ≠ 0) :
    (∑ i, (jump a x c i:ℝ)) = pol a y.1 - pol a x.1 := by
  cases c with
  | none =>
    by_cases he : x = y
    · subst y; simp [jump]
    · simp [rate,he] at h
  | some c =>
    obtain ⟨b,i⟩ := c
    by_cases hm : moves x y b i
    · rw [pol,pol,flux_step hm.1]
      by_cases hb : b.1.2 = a <;> simp [source,jump,hb]
    simp [rate,hm] at h

theorem step_cost (a : Bool) (x : Named L N) (c : Ticket L N) :
    (∑ i, |(jump a x c i:ℝ)|) ≤ 1 := by
  cases c with
  | none => simp [jump]
  | some c =>
    obtain ⟨b,i⟩ := c
    rcases g_cases x.1.spin b.1 with hg|hg <;> by_cases hb : b.1.2 = a <;>
      norm_num [jump,hg,hb,apply_ite abs]

theorem cost (a : Bool) (x : Named L N) (w : Trail L N k) :
    (∑ i, |(travel a x w i:ℝ)|) ≤ k := by
  induction k generalizing x with
  | zero => simp [travel]
  | succ k ih =>
    simp only [travel, Pi.add_apply,Int.cast_add]
    refine le_trans (sum_le_sum fun _ _ => abs_add_le _ _) ?_
    rw [sum_add_distrib,Nat.cast_succ,add_comm (k:ℝ)]
    exact add_le_add (step_cost _ _ _) (ih _ _)

theorem transported (a : Bool) (h : steps x w ≠ 0) :
    (∀ i, coord a ((finish x w).2.val i) - coord a (x.2.val i) =
      (travel a x w i:Coord L)) ∧
    (∑ i, (travel a x w i:ℝ)) = pol a (finish x w).1 - pol a x.1 := by
  induction k generalizing x with
  | zero => simp [travel,finish]
  | succ k ih =>
    rw [steps] at h
    have h₁ := left_ne_zero_of_mul h
    obtain ⟨hc,hf⟩ := ih (right_ne_zero_of_mul h)
    simp only [travel,finish,Pi.add_apply,Int.cast_add,sum_add_distrib,
      hf,step_flux a h₁]
    constructor
    · intro i
      rw [← hc,← step_coord a h₁]
      abel
    · ring

theorem closure (h : closed x π w ≠ 0) : finish x w = relabel x π ∧ steps x w ≠ 0 := by
  unfold closed at h
  split at h
  · exact ⟨by assumption,h⟩
  contradiction

theorem sum_travel (a : Bool) (h : closed x π w ≠ 0) :
    (∑ i, (travel a x w i:ℝ)) = 0 := by
  obtain ⟨he,h'⟩ := closure h
  rw [(transported a h').2,he]
  exact sub_self _

theorem cycle_perm {M : Type} [AddCommMonoid M] {C : Finset (Fin N)}
    (hC : C ∈ cycles π) (f : Fin N → M) :
    (∑ i ∈ C, f (π i)) = ∑ i ∈ C, f i := by
  refine sum_bij' (fun i _ => π i) (fun i _ => π.symm i)
    (fun _ hi => (cyclic hC).mpr hi) (fun i hi => ?_)
    (fun i _ => π.symm_apply_apply i) (fun i _ => π.apply_symm_apply i) fun _ _ => rfl
  exact (cyclic hC).mp (by simpa using hi)

theorem integral_wind (a : Bool) (h : closed x π w ≠ 0)
    {C : Finset (Fin N)} (hC : C ∈ cycles π) :
    ∃ z : ℤ, wind L (travel a x w) C = (z:ℝ) := by
  obtain ⟨he,h'⟩ := closure h
  have hc := (transported a h').1
  rw [he] at hc
  have hm : (↑(∑ i ∈ C, travel a x w i) : Coord L) = 0 := by
    rw [Int.cast_sum]
    simp only [← hc, sum_sub_distrib]
    exact sub_eq_zero.mpr (cycle_perm hC fun i => coord a (x.2.val i))
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hp : (0:ℝ) < period L := by unfold period; positivity
  use z
  rw [wind,← Int.cast_sum,hz,Int.cast_mul, Int.cast_natCast]
  exact mul_div_cancel_left₀ _ hp.ne'

theorem total_wind (a : Bool) (h : closed x π w ≠ 0) :
    ∑ C ∈ cycles π, wind L (travel a x w) C = 0 := by
  simp only [wind,← sum_div,split_sum,sum_travel a h,zero_div]

end Cycles.Path
