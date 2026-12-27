module

public import Cycles.Meter
public import Cycles.Complete

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Equiv (swap)
open Rank RForm

variable {N : ℕ} {f : Fn N} {S D : Names N} {i j : Fin N} {W : Submodule ℝ (Fn N)}

open Matrix

def zeroPad {α : Type} (s : Finset α) : (s → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun f i := if h : i ∈ s then f ⟨i,h⟩ else 0
  map_add' := by intro f g;funext i;by_cases h : i ∈ s <;> simp [h]
  map_smul' := by intro x f;funext i;by_cases h : i ∈ s <;> simp [h]

theorem zeroPad_inj {α : Type} (s : Finset α) : Function.Injective (zeroPad s) := by
  intro f g he
  funext i
  simpa [zeroPad,i.2] using congrFun he i.val

variable {d : Fn N} {U : Matrix (Perm N) (Perm N) ℝ} {k : ℕ}

def low (d : Fn N) (k : ℕ) := univ.filter fun x => d x ≤ (N:ℝ) * (k+1:ℝ) / 8

theorem low_form (hu : Frame (Q N) U d) (v : low d k → ℝ)
    (he : Uᵀ *ᵥ f = zeroPad (low d k) v) :
    energy univ f ≤ (N:ℝ) * (k+1:ℝ) / 8 * (f ⬝ᵥ f) := by
  rw [← Q_form,hu.2,form_diag,← hu.parseval,mul_sum,he]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ low d k
  · exact mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (sq_nonneg _)
  simp [zeroPad,hi]

theorem low_injective (hu : Frame (Q N) U d) (hN : 2 ≤ N) (hk : k < N) :
    Function.Injective ((meter N k).comp (U.toLin'.comp (zeroPad (low d k)))) := by
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro v hv
  let w := zeroPad (low d k) v
  let f := U *ᵥ w
  have hm : f ∈ (meter N k).ker := hv
  have he : Uᵀ *ᵥ f = w := by unfold f;rw [mulVec_mulVec,hu.1,one_mulVec]
  have hq := (ker_energy hN hk hm).trans (low_form hu v he)
  have hz : f = 0 := by
    by_contra hn
    have hh := le_of_mul_le_mul_right hq (sq_pos hn)
    have hpos : 0 < (N:ℝ)*(k+1:ℝ) := by
      have hp : 0 < N := by omega
      positivity
    linarith only [hh,hpos]
  rw [hz,mulVec_zero] at he
  change v = 0
  exact zeroPad_inj _ (he.symm.trans (map_zero _).symm)

theorem low_card (hu : Frame (Q N) U d) (hN : 2 ≤ N) (hk : k < N) :
    (low d k).card ≤ (N^2)^k := by
  have hh := LinearMap.finrank_le_finrank_of_injective (low_injective hu hN hk)
  simpa only [Module.finrank_pi,Fintype.card_coe,ListPair,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,sq,mul_pow] using hh

end Cycles.Swap
