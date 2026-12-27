module

public import Cycles.Swap

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Equiv (swap)
open Rank RForm

variable {N : ℕ} {f : Fn N} {S D : Names N} {i j : Fin N} {W : Submodule ℝ (Fn N)}

theorem Fixed.mono (h : Fixed S f) (hs : D ⊆ S) : Fixed D f :=
  fun a ha b hb => h a (hs ha) b (hs hb)

theorem fix_image {p : Perm N} (hp : ∀ x ∉ D, p x = x) (hi : i ∈ D) : p i ∈ D := by
  by_contra hn
  have he := p.injective (hp (p i) hn)
  exact hn (he.symm ▸ hi)

theorem Fixed.support (h : Fixed D f) (p : Perm N) (hp : ∀ x ∉ D, p x = x) :
    tr p f = f := by
  induction D using Finset.induction_on generalizing p with
  | empty =>
    have : p = 1 := Equiv.ext fun x => hp x (notMem_empty x)
    rw [this,tr_one]
  | @insert a D ha ih =>
    let b := p a
    have hb : b ∈ insert a D := fix_image hp (mem_insert_self _ _)
    have hw : tr (swap a b * p) f = f := by
      apply ih (h.mono (subset_insert _ _))
      intro x hx
      change swap a b (p x) = x
      by_cases he : x = a
      · rw [he]; exact Equiv.swap_apply_right a b
      have hn : x ∉ insert a D := by simp [he,hx]
      rw [hp x hn,Equiv.swap_apply_of_ne_of_ne he (fun h => hn (h ▸ hb))]
    have ht := congrArg (tr (swap a b)) hw
    rwa [tr_mul,← mul_assoc,cancel_swap,one_mul,h a (mem_insert_self _ _) b hb] at ht

theorem Fixed.coset (h : Fixed D f) (j : Fin N) {p : Perm N}
    (hp : ∀ x ∉ insert j D, p x = x) (hi : i ∈ insert j D) :
    tr p (tr (swap i j) f) = tr (swap (p i) j) f := by
  let q : Perm N := swap (p i) j * (p * swap i j)
  have he : tr q f = f := by
    apply h.support
    intro x hx
    change swap (p i) j (p (swap i j x)) = x
    by_cases ha : x = j
    · rw [ha,Equiv.swap_apply_right,Equiv.swap_apply_left]
    have hn : x ∉ insert j D := by simp [ha,hx]
    rw [Equiv.swap_apply_of_ne_of_ne (show x ≠ i from fun h => hn (h ▸ hi)) ha,hp x hn,
      Equiv.swap_apply_of_ne_of_ne (show x ≠ p i from fun h => hn (h ▸ fix_image hp hi)) ha]
  have ht := congrArg (tr (swap (p i) j)) he
  dsimp [q] at ht
  rw [tr_mul,← mul_assoc,cancel_swap,one_mul] at ht
  rw [tr_mul,ht]

def extend (D : Names N) (j : Fin N) (f : Fn N) : Fn N :=
  ∑ i ∈ insert j D, tr (swap i j) f

theorem Fixed.extend (h : Fixed D f) (j : Fin N) : Fixed (insert j D) (Swap.extend D j f) := by
  intro a ha b hb
  rw [Swap.extend,tr_sum]
  refine sum_equiv (swap a b) (fun i => (preserves ha hb i).symm) fun i hi => h.coset j ?_ hi
  exact fun x hx => Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ ha)) (fun e => hx (e ▸ hb))

theorem Stable.extend (hw : Stable S W) (hd : D ⊆ S) (hj : j ∈ S) (hf : f ∈ W) :
    Swap.extend D j f ∈ W :=
  W.sum_mem fun i hi => hw i (insert_subset hj hd hi) j hj f hf

theorem edge_extend (hj : j ∉ D) (he : extend D j f = 0) :
    ∑ i ∈ D, edge f i j = (D.card + 1 : ℝ) * (f ⬝ᵥ f) := by
  have h := congrArg (fun g => f ⬝ᵥ g) he
  simp only [extend,sum_insert hj,show swap j j = (1 : Perm N) from Equiv.swap_self j,tr_one,
    dotProduct_add,dotProduct_sum,dotProduct_zero] at h
  simp only [edge,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

def Most (S : Names N) (W : Submodule ℝ (Fn N)) (r : ℕ) :=
  ∀ D ⊆ S, ∀ f ∈ W, f ≠ 0 → Fixed D f → D.card ≤ r

theorem maximal (S : Names N) (hf : f ∈ W) (hne : f ≠ 0) :
    ∃ D ⊆ S, Most S W D.card ∧ ∃ g ∈ W, g ≠ 0 ∧ Fixed D g := by
  let A := S.powerset.filter fun D => ∃ g ∈ W, g ≠ 0 ∧ Fixed D g
  have hn : A.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),f,hf,hne,by simp [Fixed]⟩⟩
  obtain ⟨D,hd,hmax⟩ := exists_max_image A card hn
  obtain ⟨hsub,hg⟩ := mem_filter.mp hd
  exact ⟨D,mem_powerset.mp hsub,fun E he g hg gn ge =>
    hmax E (mem_filter.mpr ⟨mem_powerset.mpr he,g,hg,gn,ge⟩),hg⟩

theorem Most.pos (ha : Most S W D.card) (hs : S.Nonempty) (hf : f ∈ W) (hn : f ≠ 0) :
    0 < D.card := by
  obtain ⟨a,h⟩ := hs
  have he : Fixed {a} f := by
    intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj,show swap a a = (1 : Perm N)
      from Equiv.swap_self a,tr_one]
  simpa using ha {a} (singleton_subset_iff.mpr h) f hf hn he

theorem Most.extend_zero (ha : Most S W D.card) (hw : Stable S W) (hd : D ⊆ S)
    (hf : f ∈ W) (he : Fixed D f) (hj : j ∈ S \ D) : extend D j f = 0 := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
  by_contra h
  have hk := ha _ (insert_subset hs hd) _ (hw.extend hd hs hf) h (he.extend j)
  rw [card_insert_of_notMem hn] at hk
  omega

end Cycles.Swap
