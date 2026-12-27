module

public import Cycles.Product

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

open scoped ComplexConjugate
open CForm (n2 unit)
variable {t s z : ℝ} {p : Perm N}

variable {C D : Finset (Fin N)} {r x y : ℝ} {m : ℕ}

theorem sum_cap {α : Type} {s : Finset α} {f : α → ℝ}
    (hs : s.card ≤ N) (hx : 0 ≤ x) (hf : ∀ i ∈ s, |f i| ≤ x) :
    |∑ i ∈ s, f i| ≤ (N:ℝ)*x := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hx

def law (N : ℕ) (x y : ℝ) :=
  mean N (fun p => pairMass p x y) / ((N:ℝ)*(N-1:ℝ))

theorem cross_close (hl : Accurate L m) (h : Fits w N) (a : Bool) (p : Perm N) (x y : ℝ) :
    |obs w (beta L) a p (cross L x y N p) / beta L -
      (-diffusivity w N a / ((N:ℝ)*(N-1:ℝ))) * pairMass p x y| ≤
      (N:ℝ)*(N*(2*(1/(period L:ℝ)^m))) := by
  rw [cross_obs,pairMass,Finset.mul_sum,← sum_sub_distrib]
  refine sum_cap (card_long _ _) (by positivity) fun C hc => ?_
  rw [Finset.mul_sum,← sum_sub_distrib]
  refine sum_cap ((card_le_card (erase_subset _ _)).trans (card_long p y))
    (by positivity) fun D hd => ?_
  rw [div_mul_eq_mul_div]
  exact hl.product_close h a (long_mem hc) (long_mem (mem_erase.mp hd).2) (mem_erase.mp hd).1

theorem mean_close (hl : Accurate L m) (h : Fits w N) (a : Bool) (x y : ℝ) :
    |contribution w N (beta L) a (cross L x y) / beta L -
       -diffusivity w N a * law N x y| ≤
      882 * ((period L:ℝ)^4 / (period L:ℝ)^m) := by
  have hN : (N:ℝ) ≤ 21*(period L:ℝ)^2 := by exact_mod_cast h.bounds.2
  have hm := mean_error (cross_close hl h a · x y)
  rw [mean_scale] at hm
  rw [contribution,law]
  refine le_trans ?_ (show (N:ℝ)*(N*(2*(1/(period L:ℝ)^m))) ≤
      882 * ((period L:ℝ)^4 / (period L:ℝ)^m) from ?_)
  · convert hm using 2
    simp only [mean,← Finset.sum_div]
    ring
  calc
    _ ≤ (21*(period L:ℝ)^2)*(21*(period L:ℝ)^2*(2*(1/(period L:ℝ)^m))) := by gcongr
    _ = _ := by ring

def mobility (L : ℕ) (r : ℝ) (a : Bool) :=
  pool L (beta L) r (fun w => diffusivity w (pop w) a)

theorem mobility_near (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    ∀ᶠ L in atTop, 1/4000000 ≤ mobility L r a ∧ mobility L r a ≤ 40 := by
  filter_upwards [(total_limit hr hr').eventually
    (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with L hL
  have hh (w : Labels L) := diffusivity_bounds (show Fits w (pop w) from rfl) a
  have h₁ := pool_mono (beta_pos L).le r (u := fun _ => 1/2000000)
    (v := fun w => diffusivity w (pop w) a) fun w => (hh w).1
  have h₂ := pool_mono (beta_pos L).le r (v := fun _ => 40)
    (u := fun w => diffusivity w (pop w) a) fun w => (hh w).2
  rw [pool_const] at h₁ h₂
  unfold mobility
  constructor <;> linarith only [h₁,h₂,hL,total_le L (beta_pos L).le r]

theorem pool_div (t r c : ℝ) (f : Labels L → ℝ) :
    pool L t r f / c = pool L t r (fun w => f w / c) := by
  simp only [pool,Finset.sum_div,mul_div_assoc]

theorem pool_scale (t r c : ℝ) (f : Labels L → ℝ) :
    -pool L t r f * c = pool L t r (fun w => -f w * c) := by
  simp only [pool,neg_mul,mul_neg,Finset.sum_mul,mul_assoc,sum_neg_distrib]

end Cycles.Mark
