module

public import Cycles.Swap

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Equiv (swap)
open Rank RForm

variable {N : ℕ} {f : Fn N} {S D : Names N} {i j : Fin N} {W : Submodule ℝ (Fn N)}

theorem unit_compact (W : Submodule ℝ (Fn N)) :
    IsCompact {g : Fn N | g ∈ W ∧ g ⬝ᵥ g = 1} := by
  have hc := W.isClosed_of_finiteDimensional.inter
    (isClosed_eq (f := fun g : Fn N => g ⬝ᵥ g) (g := fun _ => (1 : ℝ))
      (by unfold dotProduct;fun_prop) continuous_const)
  apply (isCompact_Icc (a := fun _ : Perm N => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset hc
  intro g h
  have hk (x : Perm N) : g x * g x ≤ 1 := by
    have hm := single_le_sum (f := fun y => g y * g y) (fun _ _ => mul_self_nonneg _) (mem_univ x)
    exact hm.trans_eq h.2
  exact ⟨fun x => by change -1 ≤ g x;nlinarith [hk x],fun x => by
    change g x ≤ 1;nlinarith [hk x]⟩

theorem energy_smul (S : Names N) (x : ℝ) (f : Fn N) :
    energy S (x • f) = x * (x * energy S f) := by
  simp only [energy,mul_sum,edge,tr_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_sub]

theorem energy_add (S : Names N) (f g : Fn N) :
    energy S (f+g) + energy S (f-g) = 2 * energy S f + 2 * energy S g := by
  simp only [energy,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [edge,tr_add,tr_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
  ring

theorem normalize (hf : f ∈ W) (hn : f ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ x • f ∈ W ∧ (x • f) ⬝ᵥ (x • f) = 1 := by
  have hp := sq_pos hn
  refine ⟨(Real.sqrt (f ⬝ᵥ f))⁻¹,by positivity,W.smul_mem _ hf,?_⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_inv,
    Real.mul_self_sqrt hp.le,inv_mul_cancel₀ hp.ne']

def Lower (S : Names N) (W : Submodule ℝ (Fn N)) (c : ℝ) :=
  ∀ f ∈ W, c * (f ⬝ᵥ f) ≤ energy S f

theorem minimizing (S : Names N) (hf : f ∈ W) (hn : f ≠ 0) :
    ∃ c : ℝ, Lower S W c ∧ ∃ g ∈ W, g ≠ 0 ∧ energy S g = c * (g ⬝ᵥ g) := by
  obtain ⟨x,_,hx,hxu⟩ := normalize hf hn
  have hc : Continuous (energy S) := by unfold energy edge dotProduct tr;fun_prop
  obtain ⟨g,⟨hg,hu⟩,hm⟩ := (unit_compact W).exists_isMinOn ⟨x • f,hx,hxu⟩ hc.continuousOn
  refine ⟨energy S g,?_,g,hg,fun he => ?_,by rw [hu,mul_one]⟩
  · intro v hv
    by_cases he : v = 0
    · rw [he,zero_dotProduct,mul_zero];exact energy_nn _ _
    obtain ⟨y,hy,hv',hyu⟩ := normalize hv he
    have ht : energy S g ≤ energy S (y • v) := hm ⟨hv',hyu⟩
    rw [energy_smul] at ht
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hyu
    apply le_of_mul_le_mul_left _ (mul_pos hy hy)
    calc
      _ = energy S g * (y * (y * (v ⬝ᵥ v))) := by ring
      _ ≤ _ := by rw [hyu,mul_one,mul_assoc];exact ht
  rw [he,zero_dotProduct] at hu
  exact zero_ne_one hu

variable {c : ℝ}

def lowest (h : Lower S W c) : Submodule ℝ (Fn N) where
  carrier := {f | f ∈ W ∧ energy S f = c * (f ⬝ᵥ f)}
  add_mem' := by
    intro f g hf hg
    obtain ⟨hf,hq⟩ := hf
    obtain ⟨hg,hh⟩ := hg
    refine ⟨W.add_mem hf hg,le_antisymm ?_ (h _ (W.add_mem hf hg))⟩
    have hm := h _ (W.sub_mem hf hg)
    simp only [add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub] at hm ⊢
    linarith only [hm,hq,hh,energy_add S f g]
  zero_mem' := ⟨W.zero_mem,by simp [energy,edge]⟩
  smul_mem' := by
    intro x f hf
    refine ⟨W.smul_mem x hf.1,?_⟩
    rw [energy_smul,hf.2,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring

theorem Stable.lowest (hw : Stable S W) (h : Lower S W c) : Stable S (Swap.lowest h) := by
  intro i hi j hj f hf
  refine ⟨hw i hi j hj f hf.1,?_⟩
  rw [energy_invariant f (preserves hi hj),tr_iso,hf.2]

end Cycles.Swap
