module

public import Cycles.Coset
public import Cycles.Lowest

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Equiv (swap)
open Rank RForm

variable {N : ℕ} {f : Fn N} {S D : Names N} {i j : Fin N} {W : Submodule ℝ (Fn N)}

theorem energy_erase (hi : i ∈ S) (f : Fn N) :
    energy (S.erase i) f = energy S f - 2 * ∑ j ∈ S, edge f i j := by
  unfold energy
  simp only [sum_erase_eq_sub hi,sum_sub_distrib,edge_self,sub_zero]
  have h : ∑ j ∈ S, edge f j i = ∑ j ∈ S, edge f i j :=
    sum_congr rfl fun _ _ => edge_symm _ _ _
  rw [h];ring

theorem restriction (S : Names N) (f : Fn N) :
    ∑ i ∈ S, energy (S.erase i) f = (S.card - 2:ℝ) * energy S f := by
  rw [sum_congr rfl (fun i hi => energy_erase hi f),sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,sub_mul]
  rfl

theorem crossing (hd : D ⊆ S) (f : Fn N) :
    2 * (∑ j ∈ S \ D, ∑ i ∈ D, edge f i j) ≤ energy S f := by
  rw [energy,← sum_sdiff hd,two_mul]
  refine add_le_add (sum_le_sum fun j _ => ?_) ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i => edge f j i)
      hd (fun _ _ _ => edge_nn _ _ _))
    exact le_of_eq (sum_congr rfl fun _ _ => edge_symm _ _ _)
  rw [sum_comm]
  exact sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => edge_nn _ _ _)

theorem large (ha : Most S W D.card) (hw : Stable S W) (hd : D ⊆ S)
    (hf : f ∈ W) (he : Fixed D f) (h : S.card ≤ 2*D.card) :
    (S.card:ℝ) * (S.card - (D.card:ℝ)) * (f ⬝ᵥ f) ≤ energy S f := by
  refine le_trans ?_ (crossing hd f)
  rw [sum_congr rfl (fun j hj => edge_extend (mem_sdiff.mp hj).2
    (ha.extend_zero hw hd hf he hj)),sum_const,nsmul_eq_mul,card_sdiff_of_subset hd,
    Nat.cast_sub (card_le_card hd)]
  have hn : (S.card:ℝ) ≤ 2 * D.card := by exact_mod_cast h
  have ht : (D.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card hd
  nlinarith only [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2*(D.card+1:ℝ) - S.card by linarith)
    (sub_nonneg.mpr ht)) (sq_nn f)]

def threshold (S : Names N) (r : ℕ) : ℝ :=
  (S.card:ℝ) * min ((S.card-1:ℝ)/2) (S.card - (r:ℝ))

theorem small (h : 2*D.card < S.card) (hd : 0 < D.card)
    (he : ∀ i ∈ S, threshold (S.erase i) D.card * (f ⬝ᵥ f) ≤ energy (S.erase i) f) :
    (S.card:ℝ) * ((S.card-1:ℝ)/2) * (f ⬝ᵥ f) ≤ energy S f := by
  have hn : (2:ℝ)*D.card < S.card := by exact_mod_cast h
  have hn' : (2:ℝ) < S.card := by exact_mod_cast (show 2 < S.card by omega)
  have hi (i) (hi : i ∈ S) : threshold (S.erase i) D.card =
      (S.card-1:ℝ) * ((S.card-2:ℝ)/2) := by
    rw [threshold,card_erase_of_mem hi,Nat.cast_sub (show 1 ≤ S.card by omega),Nat.cast_one,
      min_eq_left (by linarith),sub_sub,show (1:ℝ)+1 = 2 by norm_num]
  have hh := sum_le_sum (s := S) (fun i hi' => (hi i hi') ▸ he i hi' :
    ∀ i ∈ S, (S.card-1:ℝ) * ((S.card-2:ℝ)/2) * (f ⬝ᵥ f) ≤ energy (S.erase i) f)
  rw [restriction,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn')
  linarith only [hh]

/-- The layer estimate, for every invariant subspace of the regular representation. -/
theorem spectrum {r : ℕ} (hw : Stable S W) (h : Most S W r) :
    Lower S W (threshold S r) := by
  induction S using Finset.strongInductionOn generalizing r W with
  | _ S ih =>
    intro v hv
    by_cases hz : v = 0
    · rw [hz,zero_dotProduct,mul_zero];exact energy_nn _ _
    by_cases hs : S = ∅
    · rw [hs,threshold,card_empty,Nat.cast_zero,zero_mul,zero_mul]
      exact energy_nn _ _
    obtain ⟨c,hc,g,hg,hg',hgc⟩ := minimizing S hv hz
    have hmg : g ∈ lowest hc := ⟨hg,hgc⟩
    obtain ⟨D,hd,ha,f,hf,hn,he⟩ := maximal S hmg hg'
    have hr := h D hd f hf.1 hn he
    have hwr := hw.lowest hc
    suffices hi : threshold S r * (f ⬝ᵥ f) ≤ energy S f by
      rw [hf.2] at hi
      exact (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right hi (sq_pos hn))
        (sq_nn v)).trans (hc _ hv)
    rw [threshold]
    rcases le_or_gt S.card (2*D.card) with hk|hk
    · refine le_trans ?_ (large ha hwr hd hf he hk)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (sub_le_sub_left (Nat.cast_le.mpr hr) _))
        (Nat.cast_nonneg _)) (sq_nn f)
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (Nat.cast_nonneg _)) (sq_nn f)) (small hk (ha.pos (nonempty_iff_ne_empty.mpr hs) hf hn) ?_)
    intro i hi
    have hw' : Stable (S.erase i) (lowest hc) :=
      fun a h₁ b h₂ => hwr a (mem_of_mem_erase h₁) b (mem_of_mem_erase h₂)
    have ha' : Most (S.erase i) (lowest hc) D.card :=
      fun E hE => ha E (hE.trans (erase_subset _ _))
    exact ih _ (erase_ssubset hi) hw' ha' f hf

end Cycles.Swap
