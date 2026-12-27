module

public import Cycles.Statement

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank
variable {L N : ℕ} {s : State L}

theorem counting (X : Fin N → Site L) (z : Site L) :
    count X z = #{i | X i = z} := Fintype.card_subtype _

theorem count_total (X : Fin N → Site L) : ∑ z, count X z = N := by
  simpa only [count,Fintype.card_sigma,Fintype.card_fin] using
    (Fintype.card_congr (Equiv.sigmaFiberEquiv X))

theorem size (X : Seats s N) : number s = N := by
  simp only [number,← X.property,count_total]

theorem seats_nonempty (h : number s = N) : Nonempty (Seats s N) := by
  let Q := (z : Site L) × Fin (s.n z).val
  let e : Fin N ≃ Q := Fintype.equivOfCardEq (by
    simp [Q,Fintype.card_sigma,← h,number])
  let X (i : Fin N) := (e i).1
  refine ⟨X,fun z => ?_⟩
  let f : {x : Q // x.1 = z} ≃ Fin (s.n z).val :=
    { toFun := fun x => Fin.cast (congrArg (fun w => (s.n w).val) x.2) x.val.2
      invFun := fun i => ⟨⟨z,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨w,i⟩,hw⟩; dsimp at hw; subst w; rfl
      right_inv := fun i => rfl }
  have he := (Equiv.subtypeEquivOfSubtype (p := fun x : Q => x.1 = z) e).trans f
  exact (Fintype.card_congr he).trans (Fintype.card_fin _)

theorem ways_pos (h : number s = N) : 0 < ways s N :=
  Fintype.card_pos_iff.mpr (seats_nonempty h)

theorem mult_pos (s : State L) : 0 < multiplicity s :=
  prod_pos fun _ _ => Nat.factorial_pos _

/-- A seam consists of one independent matching at every orbital. -/
def seamEquiv (X Y : Fin N → Site L) :
    {π : Perm N // joins X Y π} ≃ ((z : Site L) → ({i // Y i = z} ≃ {i // X i = z})) where
  toFun p z := Equiv.subtypeEquiv p.val fun i => by simp only [p.property i]
  invFun f := ⟨(Equiv.sigmaFiberEquiv Y).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv X)),
    fun i => (f (Y i) ⟨i,rfl⟩).property.symm⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv _ := by
    funext z
    apply Equiv.ext
    rintro ⟨i,hi⟩
    subst z
    rfl

theorem seam_card (X Y : Seats s N) :
    Fintype.card {π : Perm N // joins X.val Y.val π} = multiplicity s := by
  rw [Fintype.card_congr (seamEquiv X.val Y.val),Fintype.card_pi]
  refine prod_congr rfl fun z _ => ?_
  have he : Fintype.card {i // Y.val i = z} = Fintype.card {i // X.val i = z} :=
    (Y.property z).trans (X.property z).symm
  rw [Fintype.card_equiv (Fintype.equivOfCardEq he)]
  exact congrArg Nat.factorial (Y.property z)

def permute (X : Seats s N) (π : Perm N) : Seats s N :=
  (relabel ⟨s,X⟩ π).2

theorem perm_eq (X Y : Seats s N) (π : Perm N) :
    permute X π = Y ↔ joins X.val Y.val π :=
  ⟨fun h i => congrFun (congrArg Subtype.val h.symm) i,fun h => Subtype.ext (funext h).symm⟩

theorem sum_seam {M : Type} [AddCommMonoid M] (X : Seats s N) (f : Seats s N → M) :
    ∑ π, f (permute X π) = ∑ Y, multiplicity s • f Y := by
  rw [← sum_fiberwise_of_maps_to (g := permute X)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun Y _ => ?_
  have hc : #{π | permute X π = Y} = multiplicity s := by
    simpa only [Fintype.card_subtype,perm_eq] using seam_card X Y
  rw [sum_congr rfl (g := fun _ => f Y)
    (fun π h => by rw [(mem_filter.mp h).2]),sum_const,hc]

theorem ways_mul (h : number s = N) : ways s N * multiplicity s = N.factorial := by
  obtain ⟨X⟩ := seats_nonempty h
  simpa [ways,Fintype.card_perm,Perm] using (sum_seam X (fun _ => (1:ℕ))).symm

theorem repack (X Y : Seats s N) : ∃ π, permute X π = Y := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp ((seam_card X Y).symm ▸ mult_pos s :
    0 < Fintype.card {π : Perm N // joins X.val Y.val π})
  exact ⟨p.val,(perm_eq X Y _).mpr p.property⟩

end Cycles.Path
