module

public import Cycles.Statement

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Rank

/- Extracted and adapted from the uniform-permutation utilities of
takkyu2/dilute-bh-permutation-lean (Apache-2.0). Only the uniform permutation is used. -/

variable {N : ℕ}

def order (N : ℕ) : ℝ := Fintype.card (Perm N)

theorem order_pos (N : ℕ) : 0 < order N := by unfold order; positivity

theorem order_eq (N : ℕ) : order N = Nat.factorial N := by
  simp [order, Perm, Fintype.card_perm]

section Shapes

variable {L N k : ℕ}

def positive (M : Shape) := ∀ j ∈ M, 0 < j

def classes (N : ℕ) := univ.image (@profile N)

variable {M U : Shape} {i j : ℕ}

theorem profile_mem (π : Perm N) : profile π ∈ classes N := mem_image_of_mem _ (mem_univ _)

theorem representative (h : M ∈ classes N) : ∃ π : Perm N, profile π = M := by
  simpa only [classes,mem_image,mem_univ,true_and] using h

theorem profile_conj {π σ : Perm N} : IsConj π σ ↔ profile π = profile σ := by
  rw [Equiv.Perm.partition_eq_of_isConj,Nat.Partition.ext_iff];rfl

theorem profile_sum (π : Perm N) : (profile π).sum = N := by
  rw [profile,π.partition.parts_sum,Fintype.card_fin]

theorem profile_pos (π : Perm N) : positive (profile π) :=
  fun _ h => π.partition.parts_pos h

theorem profile_eq (π : Perm N) :
    profile π = π.cycleType + Multiset.replicate (N - π.cycleType.sum) 1 := by
  rw [profile,Equiv.Perm.parts_partition,Fintype.card_fin,Equiv.Perm.sum_cycleType]

theorem mem_classes : M ∈ classes N ↔ positive M ∧ M.sum = N := by
  constructor
  · intro h
    obtain ⟨π,rfl⟩ := representative h
    exact ⟨profile_pos π,profile_sum π⟩
  rintro ⟨hp,hs⟩
  let A := M.filter (fun n => 2 ≤ n)
  let B := M.filter (fun n => ¬2 ≤ n)
  have he : A+B = M := Multiset.filter_add_not (fun n => 2 ≤ n) M
  have hb : B = Multiset.replicate B.card 1 := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl,fun j hj => ?_⟩
    obtain ⟨ht,hu⟩ := Multiset.mem_filter.mp hj
    have := hp j ht
    omega
  have hsum : A.sum + B.card = N := by
    have h := congrArg Multiset.sum he
    rw [Multiset.sum_add,hs,hb,Multiset.sum_replicate,smul_eq_mul,mul_one] at h
    exact h
  obtain ⟨π,hπ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin N) (m := A)).mpr
    ⟨by rw [Fintype.card_fin];omega,fun _ ha => (Multiset.mem_filter.mp ha).2⟩
  refine mem_image.mpr ⟨π,mem_univ _,?_⟩
  rw [profile_eq,hπ,show N - A.sum = B.card by omega,← hb,he]

theorem positive_cons : positive (j ::ₘ M) ↔ 0 < j ∧ positive M := by
  simp [positive]

theorem positive_add : positive (M+U) ↔ positive M ∧ positive U := by
  simp only [positive,Multiset.mem_add,or_imp,forall_and]

theorem class_cons (hj : 0 < j) (hu : U ∈ classes N) : j ::ₘ U ∈ classes (j+N) :=
  mem_classes.mpr ⟨positive_cons.mpr ⟨hj,(mem_classes.mp hu).1⟩, by
    rw [Multiset.sum_cons,(mem_classes.mp hu).2]⟩

theorem class_add (hm : M ∈ classes k) (hu : U ∈ classes N) : M+U ∈ classes (k+N) :=
  mem_classes.mpr ⟨positive_add.mpr ⟨(mem_classes.mp hm).1,(mem_classes.mp hu).1⟩, by
    rw [Multiset.sum_add,(mem_classes.mp hm).2,(mem_classes.mp hu).2]⟩

theorem class_le (h : M ∈ classes N) (hj : j ∈ M) : j ≤ N := by
  rw [← (mem_classes.mp h).2,← Multiset.cons_erase hj,Multiset.sum_cons]
  exact Nat.le_add_right _ _

theorem shape_size (h : positive M) : M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons j M ih =>
    obtain ⟨hj,hm⟩ := positive_cons.mp h
    rw [Multiset.card_cons,Multiset.sum_cons];have := ih hm;omega

theorem class_erase (h : M ∈ classes N) (hj : j ∈ M) : M.erase j ∈ classes (N-j) := by
  obtain ⟨hp,hs⟩ := mem_classes.mp h
  have he := Multiset.cons_erase hj
  rw [← he,Multiset.sum_cons] at hs
  exact mem_classes.mpr ⟨fun _ ht => hp _ (Multiset.mem_of_mem_erase ht),by omega⟩

end Shapes

section Weights

variable {L N k : ℕ}

variable {M U : Shape} {j : ℕ}

def symfac (M : Shape) := ∏ i ∈ M.toFinset, (M.count i).factorial
def stabilizerSize (M : Shape) := M.prod * symfac M
def weight (M : Shape) : ℝ := (stabilizerSize M : ℝ)⁻¹

theorem symfac_extend {I : Finset ℕ} (h : M.toFinset ⊆ I) :
    symfac M = ∏ i ∈ I, (M.count i).factorial := by
  refine prod_subset h fun i _ hi => ?_
  rw [Multiset.count_eq_zero.mpr (by simpa using hi),Nat.factorial_zero]

theorem symfac_cons (M : Shape) (j : ℕ) :
    symfac (j ::ₘ M) = (M.count j+1)*symfac M := by
  let I := insert j M.toFinset
  have h : j ∈ I := mem_insert_self _ _
  rw [symfac_extend (M := M) (subset_insert j _),symfac,Multiset.toFinset_cons,
    ← mul_prod_erase _ _ h,← mul_prod_erase I (fun i => (M.count i).factorial) h,
    Multiset.count_cons_self,Nat.factorial_succ,mul_assoc]
  congr 2
  exact prod_congr rfl fun i hi => by rw [Multiset.count_cons,ite_eq_right (mem_erase.mp hi).1,add_zero]

theorem size_cons (M : Shape) (j : ℕ) :
    stabilizerSize (j ::ₘ M) = j * (M.count j + 1) * stabilizerSize M := by
  simp only [stabilizerSize,Multiset.prod_cons,symfac_cons];ring

@[simp] theorem size_empty : stabilizerSize 0 = 1 := by simp [stabilizerSize,symfac]
@[simp] theorem weight_empty : weight 0 = 1 := by simp [weight]

theorem size_positive (hp : positive M) : 0 < stabilizerSize M :=
  Nat.mul_pos (Multiset.prod_pos hp) (prod_pos fun _ _ => Nat.factorial_pos _)

theorem weight_pos (hp : positive M) : 0 < weight M :=
  inv_pos.mpr (Nat.cast_pos.mpr (size_positive hp))

theorem weight_nn (M : Shape) : 0 ≤ weight M := by unfold weight;positivity

theorem weight_cons (M : Shape) (hj : 0 < j) :
    weight (j ::ₘ M) * (j * ((M.count j:ℝ)+1)) = weight M := by
  simp only [weight,size_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [_root_.mul_inv_rev, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

theorem weight_add (hp : positive M) (U : Shape) : weight (M+U) ≤ weight M * weight U := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons j M ih =>
    obtain ⟨hj,hm⟩ := positive_cons.mp hp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < j * ((M.count j:ℝ)+1))
    rw [mul_right_comm _ (weight U),weight_cons M hj,Multiset.cons_add]
    refine le_trans ?_ ((weight_cons (M+U) hj).le.trans (ih hm))
    apply mul_le_mul_of_nonneg_left _ (weight_nn _)
    rw [Multiset.count_add,Nat.cast_add]
    gcongr;linarith [Nat.cast_nonneg (α := ℝ) (U.count j)]

theorem size_replicate (M : Shape) (h : 1 ∉ M) (k : ℕ) :
    stabilizerSize (M + Multiset.replicate k 1) = k.factorial * stabilizerSize M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ,Multiset.add_cons,size_cons,ih,Multiset.count_add,
      Multiset.count_eq_zero.mpr h,Multiset.count_replicate_self,Nat.factorial_succ]
    ring

theorem size_card (h : M ∈ classes N) :
    (univ.filter (fun π : Perm N => profile π = M)).card * stabilizerSize M = N.factorial := by
  obtain ⟨π,rfl⟩ := representative h
  have he : (univ.filter (fun σ : Perm N => profile σ = profile π)) =
      (univ.filter (fun σ : Perm N => σ.cycleType = π.cycleType)) := by
    ext σ;simp only [mem_filter,← profile_conj,← Equiv.Perm.isConj_iff_cycleType_eq]
  have hn : 1 ∉ π.cycleType := fun h => (lt_irrefl _) (Equiv.Perm.one_lt_of_mem_cycleType h)
  have hh := Equiv.Perm.card_of_cycleType_mul_eq (Fin N) π.cycleType
  rw [ite_eq_left ⟨π.sum_cycleType_le,fun _ => Equiv.Perm.two_le_of_mem_cycleType⟩,
    Fintype.card_fin,mul_assoc (Nat.factorial _)] at hh
  rw [he,profile_eq,size_replicate _ hn]
  exact hh

theorem profile_card (h : M ∈ classes N) :
    ((univ.filter (fun π : Perm N => profile π = M)).card : ℝ) = order N * weight M := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (size_positive (mem_classes.mp h).1)
  rw [weight,← div_eq_mul_inv,eq_div_iff hp.ne',order_eq]
  exact_mod_cast size_card h

end Weights

section ClassMean

variable {L N k : ℕ}

variable {p q : Perm N → ℝ} {M : Shape}

def E (N : ℕ) (f : Shape → ℝ) := ∑ M ∈ classes N, weight M * f M

theorem profile_sum_eq (N : ℕ) (f : Shape → ℝ) :
    ∑ π : Perm N, f (profile π) = order N * E N f := by
  rw [← sum_fiberwise_of_maps_to (g := @profile N) (t := classes N)
    (fun π _ => profile_mem π),E,mul_sum]
  refine sum_congr rfl fun M hM => ?_
  refine (sum_congr rfl (g := fun _ => f M) (fun π hπ =>
    congrArg f (mem_filter.mp hπ).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,profile_card hM,mul_assoc]

theorem E_const (N : ℕ) (c : ℝ) : E N (fun _ => c) = c := by
  apply mul_left_cancel₀ (order_pos N).ne'
  rw [← profile_sum_eq,sum_const,card_univ,nsmul_eq_mul];rfl

theorem weight_sum (N : ℕ) : ∑ M ∈ classes N, weight M = 1 := by simpa [E] using E_const N 1

theorem E_mono {f g : Shape → ℝ} (h : ∀ M ∈ classes N, f M ≤ g M) :
    E N f ≤ E N g :=
  sum_le_sum fun M hM => mul_le_mul_of_nonneg_left (h M hM) (weight_nn _)

theorem E_congr {f g : Shape → ℝ} (h : ∀ M ∈ classes N, f M = g M) :
    E N f = E N g := sum_congr rfl fun M hM => congrArg _ (h M hM)

theorem E_add (N : ℕ) (f g : Shape → ℝ) :
    E N (fun M => f M + g M) = E N f + E N g := by simp only [E,mul_add,sum_add_distrib]

theorem E_sub (N : ℕ) (f g : Shape → ℝ) :
    E N (fun M => f M - g M) = E N f - E N g := by simp only [E,mul_sub,sum_sub_distrib]

theorem E_sum {ι : Type} (N : ℕ) (I : Finset ι) (f : ι → Shape → ℝ) :
    E N (fun M => ∑ i ∈ I, f i M) = ∑ i ∈ I, E N (f i) := by
  simp only [E,mul_sum];exact sum_comm

theorem E_scale (N : ℕ) (r : ℝ) (f : Shape → ℝ) :
    E N (fun M => r * f M) = r * E N f := by
  unfold E;rw [mul_sum];exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_abs (N : ℕ) (f : Shape → ℝ) : |E N f| ≤ E N (fun M => |f M|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun _ _ => by rw [abs_mul,abs_of_nonneg (weight_nn _)]

end ClassMean

section CycleLen

variable {L N k : ℕ}

variable {π : Perm N} {x y : Fin N}

@[simp] theorem mem_orbit : y ∈ orbit π x ↔ π.SameCycle x y := by simp [orbit]

theorem orbit_self (π : Perm N) (x : Fin N) : x ∈ orbit π x :=
  mem_orbit.mpr .rfl

theorem len_pos (π : Perm N) (x : Fin N) : 0 < len π x :=
  card_pos.mpr ⟨x,orbit_self π x⟩

theorem orbit_eq (h : π.SameCycle x y) : orbit π x = orbit π y := by
  ext z;rw [mem_orbit,mem_orbit];exact ⟨h.symm.trans,h.trans⟩

theorem len_eq (h : π.SameCycle x y) : len π x = len π y := congrArg card (orbit_eq h)

theorem orbit_fixed (h : π x = x) : orbit π x = {x} := by
  ext y
  rw [mem_orbit,mem_singleton]
  refine ⟨fun hy => ?_,fun he => he ▸ Equiv.Perm.SameCycle.rfl⟩
  obtain ⟨n,-,-,rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq π hy
  clear hy
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,h]

theorem orbit_move (h : π x ≠ x) : orbit π x = (π.cycleOf x).support := by
  ext y;rw [mem_orbit,Equiv.Perm.mem_support_cycleOf_iff' h]

theorem along_injective (h : k ≤ len π x) :
    Function.Injective fun i : Fin k => (π ^ i.val) x := by
  intro i j hij
  by_cases he : π x = x
  · rw [len,orbit_fixed he,card_singleton] at h;omega
  rw [len,orbit_move he] at h
  exact Fin.ext ((π.isCycleOn_support_cycleOf x).injOn_pow_apply
    ((Equiv.Perm.mem_support_cycleOf_iff' he).mpr .rfl)
    (i.isLt.trans_le h) (j.isLt.trans_le h) hij)

def cycleCensus (M : Shape) (f : ℕ → ℝ) := (M.map fun j => j*f j).sum

theorem cycleCensus_cons (M : Shape) (j : ℕ) (f : ℕ → ℝ) :
    cycleCensus (j ::ₘ M) f = j*f j + cycleCensus M f := by simp [cycleCensus]

theorem cycleCensus_add (M U : Shape) (f : ℕ → ℝ) :
    cycleCensus (M+U) f = cycleCensus M f + cycleCensus U f := by simp [cycleCensus]

theorem cycleCensus_perm (π : Perm N) (f : ℕ → ℝ) :
    cycleCensus (profile π) f = ∑ x, f (len π x) := by
  have h (c : Perm N) (hc : c ∈ π.cycleFactorsFinset) :
      (∑ x ∈ π.support with π.cycleOf x = c, f (len π x)) =
      (c.support.card:ℝ) * f c.support.card := by
    have he : (π.support.filter fun x => π.cycleOf x = c) = c.support := by
      ext x
      rw [mem_filter,eq_comm,Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff π c hc]
      exact and_iff_right_of_imp (fun ht => Equiv.Perm.mem_cycleFactorsFinset_support_le hc ht)
    rw [he]
    have hlen (x : Fin N) (hx : x ∈ c.support) : len π x = c.support.card := by
      have hx' := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx
      rw [len,orbit_move (Equiv.Perm.mem_support.mp hx'),← Equiv.Perm.cycle_is_cycleOf hx hc]
    rw [sum_congr (s₁ := c.support) rfl (fun x hx => congrArg f (hlen x hx)),sum_const,nsmul_eq_mul]
  have he (x : Fin N) (hx : x ∈ π.supportᶜ) : len π x = 1 := by
    rw [len,orbit_fixed (by simpa [Equiv.Perm.mem_support] using hx),card_singleton]
  rw [← sum_add_sum_compl π.support,← sum_fiberwise_of_maps_to (g := π.cycleOf)
    (t := π.cycleFactorsFinset) (fun _ hx => Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx),
    sum_congr rfl h,sum_congr (s₁ := π.supportᶜ) rfl (fun x hx => congrArg f (he x hx)),
    sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,profile_eq,cycleCensus_add,π.sum_cycleType]
  simp only [cycleCensus,Equiv.Perm.cycleType_def,Multiset.map_map,sum_map_val,
    Function.comp_apply,Multiset.map_replicate,Multiset.sum_replicate,Nat.cast_one,one_mul,
    nsmul_eq_mul]

end CycleLen

section Census

def indicator (j : ℕ) (k : ℕ) : ℝ := if k = j then 1 else 0

theorem cycleCensus_indicator (M : Shape) (j : ℕ) :
    cycleCensus M (indicator j) = j * (M.count j:ℝ) := by
  induction M using Multiset.induction_on with
  | empty => simp [cycleCensus]
  | cons i M ih =>
    rw [cycleCensus_cons,ih,Multiset.count_cons]
    by_cases hi : j = i
    · subst i;simp [indicator];ring
    simp [indicator,hi,Ne.symm hi]

end Census

section Marked

variable {L N k : ℕ}

variable {M U : Shape} {i j : ℕ}

def multiplicity (j : ℕ) (M : Shape) : ℝ := M.count j

def marked (j : ℕ) (M : Shape) := j * multiplicity j M

theorem multiplicity_nn (j : ℕ) (M : Shape) : 0 ≤ multiplicity j M := Nat.cast_nonneg _
theorem marked_nn (j : ℕ) (M : Shape) : 0 ≤ marked j M :=
  mul_nonneg (Nat.cast_nonneg _) (multiplicity_nn _ _)

theorem marked_zero (h : j ∉ M) : marked j M = 0 := by
  simp [marked,multiplicity,Multiset.count_eq_zero.mpr h]

theorem marked_cons (M : Shape) (j : ℕ) :
    marked j (j ::ₘ M) = j * ((M.count j:ℝ)+1) := by
  simp [marked,multiplicity]

theorem marked_insert (hj : 0 < j) (hN : j ≤ N) (f : Shape → ℝ) :
    E N (fun M => marked j M * f M) = E (N-j) (fun M => f (j ::ₘ M)) := by
  have h : (classes N).filter (fun M => j ∈ M) =
      (classes (N-j)).image (fun M => j ::ₘ M) := by
    ext M
    rw [mem_filter,mem_image]
    refine ⟨fun ⟨hm,hj'⟩ => ⟨_,class_erase hm hj',Multiset.cons_erase hj'⟩,?_⟩
    rintro ⟨U,hu,rfl⟩
    exact ⟨by simpa [Nat.add_sub_of_le hN] using class_cons hj hu,Multiset.mem_cons_self _ _⟩
  unfold E
  refine (sum_subset (filter_subset (fun M => j ∈ M) (classes N)) ?_).symm.trans ?_
  · intro M hm hn
    have hh : j ∉ M := fun he => hn (mem_filter.mpr ⟨hm,he⟩)
    simp [marked_zero hh]
  rw [h,sum_image]
  · refine sum_congr rfl fun U _ => ?_
    rw [← mul_assoc,marked_cons,weight_cons _ hj]
  exact fun U _ V _ h => by simpa only [Multiset.erase_cons_head] using congrArg (fun W : Shape => W.erase j) h

theorem marked_erase (hj : 0 < j) (hN : j ≤ N) (f : Shape → ℝ) :
    E N (fun M => marked j M * f (M.erase j)) = E (N-j) f := by
  simpa only [Multiset.erase_cons_head] using
    marked_insert hj hN (fun M => f (M.erase j))

theorem marked_amount (h : M ∈ classes N) (n : ℕ) (hn : N ≤ n) :
    (∑ j ∈ Icc 1 n, marked j M) = N := by
  obtain ⟨π,rfl⟩ := representative h
  have hs (i : Fin N) : (∑ j ∈ Icc 1 n, indicator j (len π i)) = 1 := by
    have hi : len π i ≤ n := (by simpa [len] using card_le_univ (orbit π i) :
      len π i ≤ N).trans hn
    simp [indicator,mem_Icc.mpr ⟨len_pos π i,hi⟩]
  have he (j) : marked j (profile π) = ∑ i, indicator j (len π i) :=
    (cycleCensus_indicator _ _).symm.trans (cycleCensus_perm π _)
  simp only [he]
  rw [sum_comm];simp [hs]

theorem marked_le (h : M ∈ classes N) (j : ℕ) : marked j M ≤ N := by
  by_cases hj : j ∈ M
  · rw [← marked_amount h N le_rfl]
    exact single_le_sum (s := Icc 1 N) (f := fun i => marked i M) (fun _ _ => marked_nn _ _)
      (mem_Icc.mpr ⟨(mem_classes.mp h).1 _ hj,class_le h hj⟩)
  rw [marked_zero hj];positivity

end Marked

section SizeBias

variable {L N k : ℕ}

variable {F G : Shape → ℝ} {A δ : ℝ} {a b : ℕ}

theorem total_marked (N : ℕ) (F : Shape → ℝ) :
    (∑ j ∈ Icc 1 N, E N (fun M => marked j M * F M)) = N * E N F := by
  rw [← E_sum,← E_scale]
  exact E_congr fun M hm => by rw [← sum_mul,marked_amount hm N le_rfl]

theorem first_length (N : ℕ) (F : Shape → ℝ) :
    (∑ j ∈ Icc 1 N, E (N-j) (fun M => F (j ::ₘ M))) = N * E N F := by
  rw [← total_marked]
  exact sum_congr rfl fun j hj => (marked_insert (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 F).symm

end SizeBias

end Cycles.Rank
