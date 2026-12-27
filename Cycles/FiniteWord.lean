module

public import Cycles.Support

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

omit [NeZero n] in
theorem commutator_comm {H : Mat (Fin n)} (ha : Commute A C) (hh : Commute H C) :
    Commute (bracket H A) C := (hh.mul_left ha).sub_left (ha.mul_left hh)

omit [NeZero n] in
theorem negative_sum {f : ℕ → Mat (Fin n)} {s : Finset ℕ} (hf : ∀ i ∈ s, Commute (f i) C) :
    Commute (-∑ i ∈ s, f i) C := by
  unfold Commute SemiconjBy
  rw [neg_mul,mul_neg,Finset.sum_mul,Finset.mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun i hi => (hf i hi).eq)

theorem support_step (ha : Supported b r A) (hl : r < b) (hr : b+r+1 < n) :
    Supported b (r+1) (bracket (ringH n) A) := by
  rw [trim ha hl hr]
  intro j hj
  unfold Outside at hj
  have hc := ha j (by unfold Outside;omega)
  have h (a : ℕ) (ha : a ∈ active b r) :
      Commute (term (↑a : Fin n)) (zed j) ∧ Commute (term (↑a : Fin n)) (ex j) := by
    rw [active,mem_Icc] at ha
    have he : (↑a:Fin n).val = a := by rw [Fin.natCast_eq_mk (by omega : a<n)]
    apply term_clear
    · rw [ne_eq,Fin.ext_iff];omega
    rw [ne_eq,Fin.ext_iff,next_val];split <;> omega
  exact ⟨negative_sum (fun a hx => commutator_comm hc.1 (h a hx).1),
    negative_sum (fun a hx => commutator_comm hc.2 (h a hx).2)⟩

theorem nested_support (hl : r ≤ b) (hr : b+r < n) :
    Supported b r (nested (↑b:Fin n) r) := by
  induction r with
  | zero => exact start_support (by omega)
  | succ r ih => exact support_step (ih (by omega) (by omega)) (by omega) (by omega)

theorem built_term (a : ℕ) : Built (fun L => term (↑a:Fin (L+5))) := by
  refine (((Built.longitudinal a).mul (Built.longitudinal (a+1))).add
    (Built.transverse a)).congr ?_
  intro L;simp only [term,next,Nat.cast_succ]

theorem built_nested (hl : r ≤ b) : Built (fun L => nested (↑b:Fin (L+5)) r) := by
  induction r with
  | zero => exact Built.longitudinal b
  | succ r ih =>
    have hx := ih (by omega)
    have hg : Built (fun L => ∑ a ∈ active b r,
        bracket (term (↑a:Fin (L+5))) (nested (↑b:Fin (L+5)) r)) :=
      Built.finite fun a _ => ((built_term a).mul hx).sub (hx.mul (built_term a))
    refine hg.neg.same ?_
    filter_upwards [eventually_ge_atTop (b+r+1)] with L hL
    exact (trim (nested_support (by omega) (by omega)) (by omega) (by omega)).symm

theorem built_expect (hl : r ≤ b) (j : ℕ) : HasLimit (fun L =>
    (zed (↑j:Fin (L+5)) *ᵥ vacuum L) ⬝ᵥ (nested (↑b:Fin (L+5)) r *ᵥ vacuum L)) := by
  refine HasLimit.cong ((Built.longitudinal j).mul (built_nested hl)).limit ?_
  intro L
  dsimp only [expect]
  rw [← mulVec_mulVec,move,zed_t]

end Cycles.Optic
