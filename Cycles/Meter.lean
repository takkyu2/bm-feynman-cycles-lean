module

public import Cycles.Restrict

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Swap

open Equiv (swap)
open Rank RForm

variable {N : ℕ} {f : Fn N} {S D : Names N} {i j : Fin N} {W : Submodule ℝ (Fn N)}

abbrev ListPair (N k : ℕ) := (Fin k → Fin N) × (Fin k → Fin N)

def fiber {k : ℕ} (A B : Fin k → Fin N) : Finset (Perm N) :=
  univ.filter fun x : Perm N => x ∘ A = B

@[simp] theorem mem_fiber {k : ℕ} {A B : Fin k → Fin N} {x : Perm N} :
    x ∈ fiber A B ↔ x ∘ A = B := by simp [fiber]

def meter (N k : ℕ) : Fn N →ₗ[ℝ] (ListPair N k → ℝ) where
  toFun f := fun u => ∑ x ∈ fiber u.1 u.2, f x
  map_add' := by intro f g;funext u;simp [sum_add_distrib]
  map_smul' := by intro x f;funext u;simp [mul_sum]

theorem ker_iff {k : ℕ} :
    f ∈ (meter N k).ker ↔ ∀ A B : Fin k → Fin N, ∑ x ∈ fiber A B, f x = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h A B => congrFun h (A,B),fun h => funext fun p => h p.1 p.2⟩

theorem ker_stable (N k : ℕ) : Stable univ (meter N k).ker := by
  intro i _ j _ f hf
  rw [ker_iff] at hf ⊢
  let p : Perm N := swap i j
  intro A B
  rw [← hf (p.symm ∘ A) B]
  refine sum_equiv (Equiv.mulRight p) (fun x => ?_) (fun _ _ => rfl)
  have he : ((x * p) : Perm N) ∘ (p.symm ∘ A) = x ∘ A := by funext z;simp
  rw [mem_fiber,mem_fiber];change _ ↔ ((x * p) : Perm N) ∘ (p.symm ∘ A) = B
  rw [he]

theorem fixed_fiber (h : Fixed D f) {x y : Perm N} (he : ∀ i ∉ D, y i = x i) : f y = f x := by
  have hp : ∀ i ∉ D, (x⁻¹ * y) i = i := by
    intro i hi;rw [Equiv.Perm.mul_apply,he i hi];simp
  have hs := congrFun (h.support _ hp) x
  simpa [tr] using hs

theorem detect {k : ℕ} (hN : 0 < N) (hD : N - D.card ≤ k) (h : Fixed D f)
    (hf : f ∈ (meter N k).ker) : f = 0 := by
  let E := univ \ D
  have he : Fintype.card E ≤ Fintype.card (Fin k) := by
    simpa [E,card_sdiff_of_subset (subset_univ D)] using hD
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let A := Function.extend e Subtype.val (fun _ => (⟨0,hN⟩:Fin N))
  funext x
  have hq := ker_iff.mp hf A (x ∘ A)
  have hg (y : Perm N) (hy : y ∈ fiber A (x ∘ A)) : f y = f x := by
    apply fixed_fiber h
    intro i hi
    let a : E := ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
    have hu := congrFun (mem_fiber.mp hy) (e a)
    have hu' : A (e a) = i := e.injective.extend_apply Subtype.val _ a
    simpa only [Function.comp_apply,hu'] using hu
  rw [sum_congr rfl hg,sum_const,nsmul_eq_mul] at hq
  have hp : 0 < (fiber A (x ∘ A)).card := card_pos.mpr ⟨x,mem_fiber.mpr rfl⟩
  exact (mul_eq_zero.mp hq).resolve_left (by positivity)

theorem ker_energy {k : ℕ} (hN : 2 ≤ N) (hk : k < N) (hf : f ∈ (meter N k).ker) :
    (N:ℝ) * (k+1:ℝ) / 4 * (f ⬝ᵥ f) ≤ energy univ f := by
  have ha : Most univ (meter N k).ker (N-k-1) := by
    intro D _ g hg hn he
    by_contra h
    exact hn (detect (by omega) (by omega) he hg)
  refine le_trans ?_ (spectrum (ker_stable N k) ha _ hf)
  apply mul_le_mul_of_nonneg_right _ (sq_nn _)
  rw [threshold,card_univ,Fintype.card_fin,Nat.cast_sub (show 1 ≤ N-k by omega),
    Nat.cast_sub hk.le,Nat.cast_one,mul_div_assoc]
  have ht : (k:ℝ)+1 ≤ N := by exact_mod_cast hk
  have hh : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith [(Nat.cast_nonneg (α := ℝ) k)]))
    (Nat.cast_nonneg _)

end Cycles.Swap
