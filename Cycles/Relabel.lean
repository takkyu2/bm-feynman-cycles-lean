module

public import Cycles.Minimum
public import Cycles.Travel

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

def ticket (L : ℕ) (p : Perm N) : Equiv.Perm (Ticket L N) :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.refl _) p)

theorem change_phase (a : Bool) (p : Perm N) (d : Fin N → ℝ)
    (x : Named L N) (j : Ticket L N) :
    phase a (d ∘ p) (relabel x p) j = phase a d x (ticket L p j) := by
  cases j with
  | none => simp [phase,jump,ticket]
  | some z =>
    rcases z with ⟨b,i⟩
    change _ = phase a d x (some (b,p i))
    rw [kick_apply,kick_apply]
    change kick a (d ∘ p) x.1.spin b i = _
    unfold kick;split_ifs <;> rfl

theorem change_bose (p : Perm N) (x y : Hall w N) (j : Ticket L N) :
    bose (named ((rename w N).act x p)) (named ((rename w N).act y p)) j =
      bose (named x) (named y) (ticket L p j) := by
  rw [named_act,named_act,bose,bose]
  have hr : rate (relabel (named x) p) (relabel (named y) p) j =
      rate (named x) (named y) (ticket L p j) := by
    cases j with
    | some z => exact relabel_rate _ _ _ z.1 z.2
    | none =>
      have he : relabel (named x) p = relabel (named y) p ↔ named x = named y :=
        (Path.action L p).injective.eq_iff
      change rate _ _ none = rate _ _ none
      simp only [rate,he];rfl
  rw [hr];rfl

theorem change_cond (p : Perm N) (x y : Hall w N) (j : Ticket L N) :
    cond ((rename w N).act x p) ((rename w N).act y p) j =
      cond x y (ticket L p j) := by
  rw [cond,cond,change_bose];rfl

theorem change_varied (p : Perm N) (a : Bool) (d : Fin N → ℝ) (f : Hall w N → ℝ) :
    varied a (d ∘ p) f = varied a d (fun x => f ((rename w N).act x p)) := by
  unfold varied
  let e := (rename w N).equ p
  conv_lhs =>
    rw [← Equiv.sum_comp e]
    arg 2;ext
    rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  refine sum_equiv (ticket L p) (by simp) fun j _ => ?_
  rw [show e x = (rename w N).act x p from rfl,show e y = (rename w N).act y p from rfl,
    change_cond,named_act,change_phase]

theorem change_quad (w : Labels L) (a : Bool) (p : Perm N) (d : Fin N → ℝ) :
    quad w a (d ∘ p) = quad w a d := by
  have hm (p : Perm N) (e : Fin N → ℝ) : quad w a e ≤ quad w a (e ∘ p) := by
    obtain ⟨f,hf⟩ := (minimum w a (e ∘ p)).1
    rw [← hf,change_varied]
    exact (minimum _ _ _).2 _
  refine le_antisymm ?_ (hm p d)
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hm p.symm (d ∘ p)

theorem common (w : Labels L) (N : ℕ) (a : Bool) : response w N a 1 = 0 := by
  let f (x : Hall w N) := -pol a (named x).1
  have hh : varied a (1:Fin N → ℝ) f = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun j _ => ?_
    by_cases h : rate (named x) (named y) j = 0
    · rw [cond_zero _ _ _ h,zero_mul]
    have he : phase a 1 (named x) j = pol a (named y).1 - pol a (named x).1 := by
      simpa only [phase,Pi.one_apply,one_mul] using step_flux a h
    rw [he,show f y - f x + (pol a (named y).1 - pol a (named x).1) = 0 by unfold f;ring]
    ring
  apply dotProduct_self_eq_zero.mp
  exact le_antisymm (((minimum w a 1).2 f).trans_eq hh) (quad_nn w a _)

end Cycles.Mark
