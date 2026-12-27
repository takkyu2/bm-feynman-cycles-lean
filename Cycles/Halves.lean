module

public import Cycles.Curvature
public import Cycles.Reflection
public import Cycles.Propagate

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

def west (h : n = 2*d) (i : Fin d) : Fin n := ⟨i.val,by omega⟩
def east (h : n = 2*d) (i : Fin d) : Fin n := ⟨n-1-i.val,by omega⟩

theorem west_inj (h : n = 2*d) : Function.Injective (west h) :=
  fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)
theorem east_inj (h : n = 2*d) : Function.Injective (east h) := by
  intro i j he
  simp only [east,Fin.ext_iff] at he;omega
theorem separated (h : n = 2*d) (i j : Fin d) : west h i ≠ east h j := by
  simp only [west,east,ne_eq,Fin.ext_iff];omega

def splice (h : n = 2*d) : Fin d ⊕ Fin d ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (west h) (east h)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp;omega⟩
    rintro (i|i) (j|j) he
    · exact congrArg _ (west_inj h he)
    · exact (separated h i j he).elim
    · exact (separated h j i he.symm).elim
    exact congrArg _ (east_inj h he))

def halves (h : n = 2*d) : Space (Fin n) ≃ Space (Fin d) × Space (Fin d) :=
  ((splice h).symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem halves_def (h : n = 2*d) (x : Space (Fin n)) :
    halves h x = (x ∘ west h, x ∘ east h) := rfl

theorem halves_iff (h : n = 2*d) (x y : Space (Fin n)) :
    x = y ↔ (halves h x).1 = (halves h y).1 ∧ (halves h x).2 = (halves h y).2 := by
  rw [← Prod.ext_iff,(halves h).injective.eq_iff]

theorem west_z (h : n = 2*d) (i : Fin d) :
    zed (west h i) = duo (halves h) (zed i) 1 := by
  ext x y
  simp only [zed,duo,of_apply,diagonal_apply,Matrix.one_apply,halves_iff h x y,
    mul_ite,mul_one,mul_zero,ite_and]
  split_ifs <;> rfl

theorem east_z (h : n = 2*d) (i : Fin d) :
    zed (east h i) = duo (halves h) 1 (zed i) := by
  ext x y
  simp only [zed,duo,of_apply,diagonal_apply,Matrix.one_apply,halves_iff h x y,
    ite_mul,zero_mul,one_mul,ite_and]
  rfl

theorem west_turn (h : n = 2*d) (i : Fin d) (x : Space (Fin n)) :
    halves h (turn (west h i) x) = (turn i (halves h x).1,(halves h x).2) := by
  rw [halves_def,halves_def];ext j <;> simp [turn,rev,(west_inj h).eq_iff,
    (separated h i j).symm]

theorem east_turn (h : n = 2*d) (i : Fin d) (x : Space (Fin n)) :
    halves h (turn (east h i) x) = ((halves h x).1,turn i (halves h x).2) := by
  rw [halves_def,halves_def];ext j <;> simp [turn,rev,(east_inj h).eq_iff,separated h j i]

theorem ex_entry {α : Type} [Fintype α] [DecidableEq α] (i : α) (x y : Space α) :
    ex i x y = if turn i x = y then 1 else 0 := rfl

theorem west_x (h : n = 2*d) (i : Fin d) :
    ex (west h i) = duo (halves h) (ex i) 1 := by
  ext x y
  simp only [duo,of_apply,ex_entry,Matrix.one_apply,halves_iff h (turn _ x) y,
    west_turn,ite_mul,zero_mul,one_mul,ite_and]

theorem east_x (h : n = 2*d) (i : Fin d) :
    ex (east h i) = duo (halves h) 1 (ex i) := by
  ext x y
  simp only [duo,of_apply,ex_entry,Matrix.one_apply,halves_iff h (turn _ x) y,
    east_turn,ite_mul,zero_mul,one_mul,ite_and]

theorem west_y (h : n = 2*d) (i : Fin d) :
    skew (west h i) = duo (halves h) (skew i) 1 := by
  rw [skew,west_z,west_x,duo_mul,mul_one];rfl

theorem east_y (h : n = 2*d) (i : Fin d) :
    skew (east h i) = duo (halves h) 1 (skew i) := by
  rw [skew,east_z,east_x,duo_mul,mul_one];rfl

theorem sum_halves (h : n = 2*d) {M : Type} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i, f i) = (∑ i, f (west h i)) + ∑ i, f (east h i) := by
  rw [← Equiv.sum_comp (splice h) f,Fintype.sum_sum_type];rfl

end Cycles.Spin
