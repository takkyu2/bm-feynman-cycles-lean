module

public import Cycles.LocalWord

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

inductive Built : Family → Prop
  | word (w : List Letter) : Built (fun L => string (L+5) w)
  | zero : Built (fun _ => 0)
  | add {A B : Family} : Built A → Built B → Built (fun L => A L + B L)
  | neg {A : Family} : Built A → Built (fun L => - A L)
  | same {A B : Family} : Built A → (∀ᶠ L in atTop, A L = B L) → Built B

namespace Built
variable {A B : Family}

theorem limit (h : Built A) : converges A := by
  induction h with
  | word w => exact string_limit w
  | zero => apply (HasLimit.const 0).cong; intro L;simp [expect]
  | add _ _ ha hb =>
    apply (HasLimit.add ha hb).cong;intro L;dsimp only [expect];rw [add_mulVec,dotProduct_add]
  | neg _ ha =>
    apply (HasLimit.neg ha).cong;intro L;dsimp only [expect];rw [neg_mulVec,dotProduct_neg]
  | same _ h ih =>
    refine HasLimit.transfer ih ?_
    filter_upwards [h] with L hl
    rw [hl]

theorem congr (h : Built A) (he : ∀ L, A L = B L) : Built B :=
  h.same (Eventually.of_forall he)

theorem sub (ha : Built A) (hb : Built B) : Built (fun L => A L - B L) :=
  (ha.add hb.neg).congr (fun _ => (sub_eq_add_neg _ _).symm)

theorem word_mul (p : List Letter) (h : Built B) :
    Built (fun L => string (L+5) p * B L) := by
  induction h with
  | word w => exact (Built.word (p++w)).congr fun _ => string_append p w
  | zero => simp only [mul_zero];exact zero
  | add _ _ ha hb => simp only [mul_add];exact ha.add hb
  | neg _ ha => simp only [mul_neg];exact ha.neg
  | same _ he ih =>
    refine ih.same ?_
    filter_upwards [he] with L hl;rw [hl]

theorem mul (ha : Built A) (hb : Built B) : Built (fun L => A L * B L) := by
  induction ha with
  | word w => exact word_mul w hb
  | zero => simp only [zero_mul];exact zero
  | add _ _ hx hy => simp only [add_mul];exact hx.add hy
  | neg _ hx => simp only [neg_mul];exact hx.neg
  | same _ he ih =>
    refine ih.same ?_
    filter_upwards [he] with L hl;rw [hl]

theorem finite {X : Type} {s : Finset X} {f : (L : ℕ) → X → Mat (Fin (L+5))}
    (h : ∀ i ∈ s, Built (fun L => f L i)) : Built (fun L => ∑ i ∈ s, f L i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem first (i : ℕ) : Built (fun L => majA (↑i:Fin (L+5))) := by
  refine (Built.word [(false,i)]).congr ?_
  intro L;simp [string,fieldOp]

theorem second (i : ℕ) : Built (fun L => majB (↑i:Fin (L+5))) := by
  refine (Built.word [(true,i)]).congr ?_
  intro L;simp [string,fieldOp]

theorem transverse (i : ℕ) : Built (fun L => ex (↑i:Fin (L+5))) :=
  ((first i).mul (second i)).congr fun _ => ab_eq _

theorem longitudinal (i : ℕ) : Built (fun L => zed (↑i:Fin (L+5))) := by
  induction i with
  | zero =>
    refine (first 0).congr ?_
    intro L
    have he : Iio (0 : Fin (L+5)) = ∅ := by ext i;simp
    simp only [Nat.cast_zero,majA,stringOp,he,mask_empty,mul_one]
  | succ i ih =>
    refine (ih.mul ((second i).mul (first (i+1)))).same ?_
    filter_upwards [eventually_ge_atTop i] with L h
    have hj : (↑i:Fin (L+5)).val + 1 = (↑(i+1:ℕ):Fin (L+5)).val := by
      rw [Fin.natCast_eq_mk (by omega : i<L+5),Fin.natCast_eq_mk (by omega : i+1<L+5)]
    rw [ba_next hj,← mul_assoc,zed_sq,one_mul]

end Built

end Cycles.Optic
