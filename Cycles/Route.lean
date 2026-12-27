module

public import Cycles.Seats
public import Cycles.Sector

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank
variable {L N : ℕ} {s t : State L} {b : Bit L} {x y : Named L N} {i : Fin N}

theorem axis_ne (a : Bool) : (axis a : Site L) ≠ 0 := by
  have : Fact (1 < L+5) := ⟨by omega⟩
  cases a <;> simp [axis]

theorem tip_ne (e : Edge L) : tip e ≠ e.1 :=
  fun he => axis_ne e.2 (add_left_cancel (he.trans (add_zero e.1).symm))

theorem distinct (s : State L) (b : Bit L) : arr s b ≠ dep s b := by
  unfold arr dep
  split
  · exact tip_ne _
  · exact (tip_ne _).symm

theorem returned (h : Hop s t b) : dep t b = arr s b ∧ arr t b = dep s b := by
  simp only [dep,arr,h.2.1,diff_flip]
  rcases g_cases s.spin b.1 with he|he <;> norm_num [he]

theorem counts (h : Hop s t b) (z : Site L) :
    ((t.n z).val:ℤ) = (s.n z).val - (if dep s b = z then 1 else 0) +
      (if arr s b = z then 1 else 0) := by
  rw [h.2.2 z]
  rcases g_cases s.spin b.1 with he|he <;> norm_num [dep,arr,inc,he] <;> ring

theorem loss (h : Hop s t b) : (s.n (dep s b)).val = (t.n (dep s b)).val + 1 := by
  have he := counts h (dep s b)
  rw [ite_eq_left rfl,ite_eq_right (distinct _ _)] at he
  omega

theorem gain (h : Hop s t b) : (t.n (arr s b)).val = (s.n (arr s b)).val + 1 := by
  simpa only [(returned h).1] using loss h.rev

theorem departure (h : Hop s t b) : 0 < (s.n (dep s b)).val := by rw [loss h];omega

theorem mult_step (h : Hop s t b) :
    (s.n (dep s b)).val * multiplicity t = (t.n (arr s b)).val * multiplicity s := by
  let S := (univ.erase (dep s b)).erase (arr s b)
  have hs : arr s b ∈ univ.erase (dep s b) := mem_erase.mpr ⟨distinct _ _,mem_univ _⟩
  have he : (∏ z ∈ S, (t.n z).val.factorial) = ∏ z ∈ S, (s.n z).val.factorial := by
    refine prod_congr rfl fun z hz => ?_
    have hn := counts h z
    rw [ite_eq_right (mem_erase.mp (mem_erase.mp hz).2).1.symm,
      ite_eq_right (mem_erase.mp hz).1.symm] at hn
    rw [show (t.n z).val = (s.n z).val by omega]
  have hd (u : State L) : multiplicity u = (u.n (dep s b)).val.factorial *
      ((u.n (arr s b)).val.factorial * ∏ z ∈ S, (u.n z).val.factorial) := by
    rw [multiplicity,← mul_prod_erase _ _ (mem_univ (dep s b)),← mul_prod_erase _ _ hs]
  rw [hd t,hd s,he,loss h,gain h,Nat.factorial_succ,Nat.factorial_succ]
  ring

theorem ways_step (h : Hop s t b) (hn : number s = N) :
    ways t N * (t.n (arr s b)).val = ways s N * (s.n (dep s b)).val := by
  apply mul_right_cancel₀ (mult_pos s).ne'
  rw [mul_assoc,← mult_step h,mul_left_comm,ways_mul ((one_move h).2.1.trans hn),
    mul_right_comm, ways_mul hn, mul_comm]

theorem count_update (X : Fin N → Site L) (i : Fin N) (a z : Site L) :
    (count (Function.update X i a) z : ℤ) =
    count X z - (if X i = z then 1 else 0) + (if a = z then 1 else 0) := by
  simp only [counting,← sum_boole]
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j =>
    if X j = z then (1:ℤ) else 0) (mem_univ i),add_sub_cancel_right, Function.update_self]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

def route (X : Seats s N) (h : Hop s t b) (i : Fin N) (hi : X.val i = dep s b) :
    Seats t N :=
  ⟨Function.update X.val i (arr s b), fun z => Int.ofNat_injective (by
    have e := count_update X.val i (arr s b) z
    rw [hi,X.property,← counts h] at e
    exact e)⟩

theorem route_unique {X : Seats s N} {Y : Seats t N} (h : Hop s t b)
    (hi : X.val i = dep s b) :
    moves ⟨s,X⟩ ⟨t,Y⟩ b i ↔ Y = route X h i hi :=
  ⟨fun hm => Subtype.ext hm.2.2, by rintro rfl;exact ⟨h,hi,rfl⟩⟩

theorem moves_back (hm : moves x y b i) : moves y x b i := by
  obtain ⟨h,hi,he⟩ := hm
  refine ⟨h.rev,?_,?_⟩
  · rw [he,(returned h).1,Function.update_self]
  rw [he,(returned h).2,Function.update_idem,← hi,Function.update_eq_self]

/-- For *each* source name placement, there are precisely n_dep legal choices. -/
theorem route_count (X : Seats s N) (h : Hop s t b) :
    (∑ i, ∑ Y : Seats t N, if moves ⟨s,X⟩ ⟨t,Y⟩ b i then (1:ℕ) else 0) =
      (s.n (dep s b)).val := by
  rw [← X.property,counting,card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : X.val i = dep s b
  · simp [route_unique h hi,hi]
  · simp [moves,hi]

end Cycles.Path
