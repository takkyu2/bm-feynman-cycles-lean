module

public import Cycles.Uniform

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Rank

variable {N : ℕ} {π : Perm N} {i j : Fin N} {C : Finset (Fin N)}

theorem orbit_mem (π : Perm N) (i : Fin N) : orbit π i ∈ cycles π :=
  mem_image_of_mem _ (mem_univ i)

theorem of_mem (hc : C ∈ cycles π) (hi : i ∈ C) : orbit π i = C := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  exact orbit_eq (mem_orbit.mp hi).symm

theorem cyclic (hc : C ∈ cycles π) : π i ∈ C ↔ i ∈ C := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  simp only [mem_orbit]
  have h : π.SameCycle i (π i) := ⟨1,by simp⟩
  exact ⟨fun p => p.trans h.symm, fun p => p.trans h⟩

theorem preimage (hc : C ∈ cycles π) :
    (univ.filter fun i => orbit π i = C) = C := by
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h => h ▸ orbit_self π i,of_mem hc⟩

theorem split_sum {M : Type*} [AddCommMonoid M] (π : Perm N) (f : Fin N → M) :
    (∑ C ∈ cycles π, ∑ i ∈ C, f i) = ∑ i, f i := by
  rw [← sum_fiberwise_of_maps_to (t := cycles π) (g := orbit π) (fun i _ => orbit_mem π i)]
  exact sum_congr rfl fun C h => by rw [preimage h]

theorem cycle_sum (π : Perm N) (f : ℕ → ℝ) :
    (∑ C ∈ cycles π, (C.card:ℝ) * f C.card) = cycleCensus (profile π) f := by
  rw [cycleCensus_perm,← split_sum π]
  apply sum_congr rfl
  intro C hC
  rw [sum_congr rfl (g := fun _ => f C.card) (fun i hi => by rw [len,of_mem hC hi]),
      sum_const,nsmul_eq_mul]

def tail (u : ℕ) (M : Shape) : ℝ := cycleCensus M (fun j => if u ≤ j then 1 else 0)

theorem tail_sum (π : Perm N) (a : ℝ) :
    ∑ C ∈ long π a, (C.card:ℝ) = tail (cut a N) (profile π) := by
  simp [long,sum_filter,tail,← cycle_sum]

theorem tail_cons (u j : ℕ) (M : Shape) :
    tail u (j ::ₘ M) = (if u ≤ j then (j:ℝ) else 0) + tail u M := by
  simp [tail,cycleCensus_cons]

theorem tail_split {u : ℕ} {M : Shape} (hm : M ∈ classes N) :
    tail u M = ∑ j ∈ Icc u N, marked j M := by
  obtain ⟨π,rfl⟩ := representative hm
  have he (j : ℕ) : marked j (profile π) = ∑ i, indicator j (len π i) :=
    (cycleCensus_indicator _ _).symm.trans (cycleCensus_perm π _)
  simp only [tail,cycleCensus_perm,he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi : len π i ≤ N := by simpa [len] using card_le_univ (orbit π i)
  simp [indicator,hi]

theorem tail_mean {u : ℕ} (hu : 0 < u) (n : ℕ) :
    E n (tail u) = ((n + 1 - u : ℕ) : ℝ) := by
  rw [E_congr (g := fun M => ∑ j ∈ Icc u n, marked j M)
    (fun _ h => tail_split h), E_sum n (Icc u n) marked]
  have h (j : ℕ) (hj : j ∈ Icc u n) : E n (marked j) = 1 := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    simpa only [mul_one,E_const] using marked_insert (hu.trans_le hl) hr (fun _ => 1)
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]

theorem cut_pos (a : ℝ) (N : ℕ) : 0 < cut a N :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem mean_fraction (N : ℕ) (a : ℝ) :
    mean N (fun π => fraction π a) = ((N + 1 - cut a N : ℕ) : ℝ) / N := by
  simp only [fraction,tail_sum,mean,← sum_div]
  rw [div_right_comm,profile_sum_eq N (tail _),mul_div_cancel_left₀ _ (order_pos _).ne',
    tail_mean (cut_pos _ _)]

/-- Remove exactly the selected cycle, even if its length has multiplicity > 1. -/
def ordered (u v : ℕ) (M : Shape) :=
  tail u M * tail v M -
    cycleCensus M (fun j => if u ≤ j then (if v ≤ j then (j:ℝ) else 0) else 0)

theorem ordered_perm (π : Perm N) (a b : ℝ) :
    pairMass π a b = ordered (cut a N) (cut b N) (profile π) := by
  rw [pairMass,ordered,← tail_sum,← tail_sum,← cycle_sum,sum_mul]
  have hd : (∑ C ∈ cycles π, (C.card:ℝ) *
      (if cut a N ≤ C.card then (if cut b N ≤ C.card then (C.card:ℝ) else 0) else 0)) =
      ∑ C ∈ long π a, (C.card:ℝ) * (if cut b N ≤ C.card then (C.card:ℝ) else 0) := by
    simp [long,sum_filter]
  rw [hd,← sum_sub_distrib]
  apply sum_congr rfl
  intro C hc
  have hc' := (mem_filter.mp hc).1
  rw [← mul_sum,← mul_sub]
  by_cases h : cut b N ≤ C.card
  · rw [ite_eq_left h,sum_erase_eq_sub (show C ∈ long π b from mem_filter.mpr ⟨hc',h⟩)]
  · rw [ite_eq_right h,erase_eq_of_notMem (show C ∉ long π b by simp [long,h]),sub_zero]

theorem ordered_split (u v : ℕ) {M : Shape} (hm : M ∈ classes N) :
    ordered u v M = ∑ j ∈ Icc u N, marked j M *
      (tail v M - (if v ≤ j then (j:ℝ) else 0)) := by
  simp only [ordered,tail_split (u := u) hm,sum_mul,mul_sub,sum_sub_distrib]
  congr 1
  obtain ⟨π,rfl⟩ := representative hm
  have he (j : ℕ) : marked j (profile π) = ∑ i, indicator j (len π i) :=
    (cycleCensus_indicator _ _).symm.trans (cycleCensus_perm π _)
  simp only [cycleCensus_perm,he,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi : len π i ≤ N := by simpa [len] using card_le_univ (orbit π i)
  simp only [indicator,ite_mul,zero_mul,one_mul]
  rw [sum_ite_eq]
  simp [hi]

theorem ordered_mean_sum {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (N : ℕ) :
    E N (ordered u v) = ∑ j ∈ Icc u N, ((N-j+1-v : ℕ) : ℝ) := by
  let F (j : ℕ) (M : Shape) :=
    marked j M * (tail v M - (if v ≤ j then (j:ℝ) else 0))
  rw [E_congr (g := fun M => ∑ j ∈ Icc u N, F j M) (fun _ h => ordered_split _ _ h),
    E_sum _ _ F]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hl,hr⟩ := mem_Icc.mp hj
  unfold F
  rw [marked_insert (hu.trans_le hl) hr,← tail_mean hv]
  apply E_congr
  intro M _
  simp [tail_cons]

def tri (m : ℕ) : ℝ := m * ((m:ℝ)-1) / 2

theorem staircase (N u v : ℕ) (_hu : 0 < u) (hv : 0 < v) :
    (∑ j ∈ Icc u N, ((N-j+1-v : ℕ) : ℝ)) = tri (N+2-u-v) := by
  let m := N+2-u-v
  have h : Icc u N = Ico u (N+1) := by ext; simp
  rw [h,sum_Ico_eq_sum_range]
  have hs : (∑ j ∈ range m, ((N-(u+j)+1-v : ℕ) : ℝ)) =
      ∑ i ∈ range m, (i:ℝ) := by
    conv_rhs => rw [← sum_range_reflect _ m]
    refine sum_congr rfl fun j _ => ?_
    unfold m
    congr 1
    omega
  have htr : (∑ j ∈ range (N+1-u), ((N-(u+j)+1-v : ℕ) : ℝ)) =
      ∑ j ∈ range m, ((N-(u+j)+1-v : ℕ) : ℝ) := by
    symm
    by_cases he : v = 1
    · have h' : m = N+1-u := by unfold m;omega
      rw [h']
    apply sum_subset (range_mono (by unfold m;omega))
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    unfold m at hj
    simp [show N-(u+j)+1-v=0 by omega]
  rw [htr,hs,← Nat.cast_sum]
  change _ = tri m
  unfold tri
  rcases Nat.eq_zero_or_pos m with he|he
  · simp [he]
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub he]
  exact_mod_cast sum_range_id_mul_two m

theorem mean_pair (N : ℕ) (a b : ℝ) :
    mean N (fun π => pairMass π a b) = tri (N+2-cut a N-cut b N) := by
  simp only [ordered_perm]
  rw [mean_eq N (ordered _ _),ordered_mean_sum (cut_pos _ _) (cut_pos _ _),
      staircase _ _ _ (cut_pos _ _) (cut_pos _ _)]

end Cycles.Rank
