module

public import Cycles.Ratio
public import Cycles.RingGap
public import Cycles.Tensor

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix RForm
variable {L : ℕ}

abbrev Line (L : ℕ) := Bool × Coord L × Fin 4

theorem lines_card (L : ℕ) : Fintype.card (Line L) = 8*period L := by
  simp [Line,Coord,period];ring

def atBit (l : Line L) (i : Fin (L+5)) : Bit L :=
  let z := ZMod.finEquiv _ i
  ((if l.1 then (l.2.1,z) else (z,l.2.1),l.1),l.2.2)

def linearize (L : ℕ) : Line L × Fin (L+5) ≃ Bit L where
  toFun v := atBit v.1 v.2
  invFun b := ((b.1.2,if b.1.2 then b.1.1.1 else b.1.1.2,b.2),
    (ZMod.finEquiv _).symm (if b.1.2 then b.1.1.2 else b.1.1.1))
  left_inv := by
    rintro ⟨⟨a,z,j⟩,i⟩
    cases a <;> simp [atBit]
  right_inv := by
    rintro ⟨⟨⟨x,y⟩,a⟩,j⟩
    cases a <;> simp [atBit]

def rows (L : ℕ) : Word L ≃ (Line L → Space (Fin (L+5))) :=
  ((linearize L).symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem rows_apply (x : Word L) (l : Line L) (i : Fin (L+5)) :
    rows L x l i = x (atBit l i) := rfl

theorem successor (l : Line L) (i : Fin (L+5)) :
    along (atBit l i) = atBit l (next i) := by
  rcases l with ⟨a,z,j⟩
  cases a <;> simp [along,tip,axis,atBit,next]

theorem row_turn (x : Word L) (l : Line L) (i : Fin (L+5)) :
    rows L (turn (atBit l i) x) l = turn i (rows L x l) := by
  funext j
  have he : atBit l j = atBit l i ↔ j = i := by
    rw [← show linearize L (l,j) = atBit l j from rfl,
      ← show linearize L (l,i) = atBit l i from rfl,(linearize L).injective.eq_iff]
    simp
  simp only [rows_apply,turn,rev,mem_singleton,he]

theorem other_rows (x : Word L) {l m : Line L} (hm : m ≠ l) (i : Fin (L+5)) :
    rows L (turn (atBit l i) x) m = rows L x m := by
  funext j
  have he : atBit m j ≠ atBit l i := fun h => hm (congrArg Prod.fst
    ((linearize L).injective (a₁:=(m,j)) (a₂:=(l,i)) h))
  simp only [rows_apply,turn,rev,mem_singleton,ite_eq_right he]

theorem bits_sum (f : Bit L → ℝ) : ∑ b, f b = ∑ l, ∑ i, f (atBit l i) := by
  rw [← Equiv.sum_comp (linearize L) f,Fintype.sum_prod_type];rfl

theorem row_links (x : Word L) :
    links along x = ∑ l, links next (rows L x l) := by
  rw [links,bits_sum]
  simp only [links,rows_apply,successor]

theorem row_vector (v : Line L → Vec (Fin (L+5))) (x : Word L) :
    (spinK L *ᵥ tensor (rows L) v) x =
    ∑ l, (ringH (L+5) *ᵥ v l) (rows L x l) * ∏ m ∈ univ.erase l, v m (rows L x m) := by
  rw [spin_eq,ising_vec,row_links,bits_sum,sum_mul,← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [ringH,ising_vec,neg_mul,add_mul,Finset.sum_mul]
  congr 2
  · rw [tensor,← mul_prod_erase _ _ (mem_univ l),mul_assoc]
  exact sum_congr rfl fun i _ => by
    rw [tensor,← mul_prod_erase _ _ (mem_univ l),row_turn]
    congr 1
    exact prod_congr rfl fun m hm => by rw [other_rows x (mem_erase.mp hm).1]

theorem row_eigen {v : Line L → Vec (Fin (L+5))} {d : Line L → ℝ}
    (h : ∀ l, ringH (L+5) *ᵥ v l = d l • v l) :
    spinK L *ᵥ tensor (rows L) v = (∑ l, d l) • tensor (rows L) v := by
  funext x
  rw [row_vector,Pi.smul_apply,smul_eq_mul,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [h,Pi.smul_apply,smul_eq_mul,mul_assoc,tensor,← mul_prod_erase _ _ (mem_univ l)]

theorem spin_frame {U : Mat (Fin (L+5))} {d : Vec (Fin (L+5))} (h : Frame (ringH _) U d) :
    Frame (spinK L) (tensors (rows L) U) (multi (rows L) d) := by
  apply tensors_frame _ h.1
  intro y
  exact row_eigen (v:=fun i => U.col (rows L y i)) (d:=fun i => d (rows L y i))
    (fun _ => h.eigen _)

theorem heat_product (L : ℕ) (t : ℝ) :
    heat t (spinK L) = tensors (rows L) (heat t (ringH (L+5))) := by
  obtain ⟨U,d,h⟩ := RForm.split (ising_sym (@next (L+5) _))
  exact tensors_heat (rows L) h (spin_frame h) t

theorem spin_partition (L : ℕ) (t : ℝ) :
    spinZ L t = (heat t (ringH (L+5))).trace ^ (8*period L) := by
  rw [spinZ,heat_product,tensors_trace,lines_card]

end Cycles.Spin
