module

public import Cycles.Lifted

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

open Spin Mark Optic
variable {w w' : Labels L} {u v : Word L → ℝ}

def atSite (a : Bool) (z : Coord L) (i : Fin (L+5)) : Site L :=
  if a then (z,ZMod.finEquiv _ i) else (ZMod.finEquiv _ i,z)

theorem site_sum (a : Bool) (f : Site L → ℝ) :
    ∑ x, f x = ∑ z, ∑ i, f (atSite a z i) := by
  rw [Fintype.sum_prod_type]
  cases a
  · rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have h := Equiv.sum_comp (ZMod.finEquiv (L+5)).toEquiv (fun x => f (x,y))
    simpa [atSite] using h.symm
  refine sum_congr rfl fun x _ => ?_
  have h := Equiv.sum_comp (ZMod.finEquiv (L+5)).toEquiv (fun y => f (x,y))
  simpa [atSite] using h.symm

theorem axis_pol (a : Bool) (s : State L) : pol a s = ∑ x, (g s.spin (x,a):ℝ) := by
  rw [pol,flux,Fintype.sum_prod_type]
  simp only [source,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem pol_bound (a : Bool) (s : State L) : |pol a s| ≤ volume L := by
  rw [axis_pol]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (x : Site L) (_ : x ∈ univ) : |(g s.spin (x,a):ℝ)| ≤ 1 := by
    rcases g_cases s.spin (x,a) with h|h <;> simp [h]
  simpa only [sum_const,card_univ,card_site,nsmul_eq_mul,mul_one] using sum_le_sum h

theorem g_sign (x : Word L) (e : Edge L) :
    2*(g x e:ℝ)-1 = ∏ c, Spin.sign (x (e,c)) := by
  let h (j : Fin 4) := zsign (x (e,j))
  have hh : (∏ j, h j)^2 = 1 := by
    rw [← prod_pow];apply prod_eq_one
    intro j _;unfold h;cases x (e,j) <;> norm_num [zsign]
  have he : ∏ j, h j = 1 ∨ ∏ j, h j = -1 := by
    rcases sq_eq_one_iff.mp hh with hh|hh
    · exact Or.inl hh
    exact Or.inr hh
  simp only [g,Spin.sign,← Int.cast_prod]
  unfold h at he
  rcases he with he|he <;> rw [he] <;> norm_num

def strandVec (a : Bool) (z : Coord L) (i : Fin (L+5)) (l : Line L) :=
  if l.1 = a ∧ l.2.1 = z then zed i *ᵥ vacuum L else vacuum L

def atEdge (a : Bool) (z : Coord L) (i : Fin (L+5)) :=
  tensor (rows L) (strandVec a z i)

theorem line_factor (f : Line L → ℝ) :
    ∏ l, f l = ∏ b, ∏ y, ∏ c, f (b,y,c) := by simp only [Fintype.prod_prod_type]

theorem edge_apply (a : Bool) (z : Coord L) (i : Fin (L+5)) (x : Word L) :
    atEdge a z i x = (2*(g x (atSite a z i,a):ℝ)-1)*productGround L x := by
  let f (l : Line L) := if l.1=a ∧ l.2.1=z then Spin.sign (x (atBit l i)) else 1
  have hh : ∏ l, f l = ∏ c, Spin.sign (x ((atSite a z i,a),c)) := by
    rw [line_factor,prod_eq_single a]
    · rw [prod_eq_single z]
      · exact prod_congr rfl fun c _ => by simp [f,atBit,atSite]
      · intro y _ hy; simp [f,hy]
      simp
    · intro b _ hb;simp [f,hb]
    simp
  rw [g_sign,← hh,atEdge,productGround,tensor,tensor,← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  unfold strandVec f
  split
  · rw [zed_vec,rows_apply]
  rw [one_mul]

end Cycles.Probe
