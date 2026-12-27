module

public import Cycles.Edged

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

open Spin Mark Optic
variable {w w' : Labels L} {u v : Word L → ℝ}

theorem spin_propagate (L : ℕ) (t : ℝ) :
    propagate (spinK L) (spinFloor L) t =
      tensors (rows L) (propagate (ringH (L+5)) (Spin.base (L+5)) t) := by
  ext x y
  rw [propagate,propagate,heat_product]
  simp only [tensors,of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,
    card_univ,lines_card,floor_eq,← exp_nat_mul]
  ring_nf

theorem parity_zero (i : Fin (L+5)) :
    (zed i *ᵥ vacuum L) ⬝ᵥ vacuum L = 0 := by
  have hp : parity (Fin (L+5)) * zed i = -(zed i * parity (Fin (L+5))) :=
    zm_anti _ _ (mem_univ _)
  have h := move (parity (Fin (L+5))) (zed i *ᵥ vacuum L) (vacuum L)
  rw [show (parity (Fin (L+5)))ᵀ = parity (Fin (L+5)) from mask_t _,(ground L).2.2.1,
    mulVec_mulVec,hp,neg_mulVec,← mulVec_mulVec,(ground L).2.2.1,neg_dotProduct] at h
  linarith only [h]

theorem strand_corr (a : Bool) (z : Coord L) (i j : Fin (L+5)) (t : ℝ) :
    atEdge a z i ⬝ᵥ propagate (spinK L) (spinFloor L) t *ᵥ atEdge a z j =
    correlation (vacuum L) i j t ^ 4 := by
  rw [atEdge,atEdge,spin_propagate,tensor_apply,tensor_dot]
  have ha := prop_fixed (ground L).gap.1 (ground L).gap.2.2.1 t
  rw [line_factor,prod_eq_single a]
  · rw [prod_eq_single z]
    · simp only [strandVec,ite_true,and_self,prod_const,card_univ,Fintype.card_fin,correlation]
    · intro y _ hy;simp [strandVec,hy,ha,(ground L).2.1]
    simp
  · intro b _ hb;simp [strandVec,hb,ha,(ground L).2.1]
  simp

theorem strand_other (a : Bool) (z y : Coord L) (h : z ≠ y) (i j : Fin (L+5)) (t : ℝ) :
    atEdge a z i ⬝ᵥ propagate (spinK L) (spinFloor L) t *ᵥ atEdge a y j = 0 := by
  rw [atEdge,atEdge,spin_propagate,tensor_apply,tensor_dot]
  apply prod_eq_zero (mem_univ (a,z,(0:Fin 4)))
  simp only [strandVec,h,and_false,ite_false,ite_true,and_self,
    prop_fixed (ground L).gap.1 (ground L).gap.2.2.1,parity_zero]

def totalField (L : ℕ) (a : Bool) := ∑ z : Coord L, ∑ i, atEdge a z i

theorem total_apply (L : ℕ) (a : Bool) (x : Word L) (w : Labels L) :
    totalField L a x = (2*pol a (liftSpin w x) - volume L)*productGround L x := by
  have h : ∑ y : Site L, ((2:ℝ)*(g x (y,a):ℝ)-1) =
      2*pol a (liftSpin w x) - volume L := by
    rw [axis_pol,sum_sub_distrib,← mul_sum,sum_const,card_univ,card_site,nsmul_eq_mul,mul_one]
    rfl
  rw [← h,site_sum a,totalField]
  simp only [Finset.sum_apply,edge_apply,Finset.sum_mul]

end Cycles.Probe
