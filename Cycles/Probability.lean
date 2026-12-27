module

public import Cycles.Macro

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

theorem mass_cap (p : Perm N) (x : ℝ) (hn : 2 ≤ N) :
    pairMass p x x ≤ 2*((N:ℝ)*(N-1:ℝ)) := by
  have hu : (2:ℝ) ≤ N := by exact_mod_cast hn
  refine le_trans ?_ (show (N:ℝ)*(N:ℝ) ≤ 2*((N:ℝ)*(N-1:ℝ)) by
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) N)])
  have hh : ∑ C ∈ long p x, (C.card:ℝ) ≤ N :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans_eq
      (cards_sum p)
  refine (sum_le_sum (s := long p x) (g := fun C => (C.card:ℝ)*N) ?_).trans ?_
  · intro C _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans hh) (Nat.cast_nonneg _)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

theorem obs_nonnegative (w : Labels L) (a : Bool) (p : Perm N) (ht : 0 ≤ t)
    {f : Test N} (hf : ∀ v, 0 ≤ f v) : 0 ≤ obs w t a p f :=
  tsum_nonneg (block_nn a p w ht hf)

theorem Prepared.each (hl : Prepared L z) (h : Fits w N) (a : Bool) (p : Perm N)
    (hx : 0 ≤ x) (hz : 0 < z) (hz' : z ≤ 1) (hs : 100000*z ≤ x^2/2000000) :
    (z^3/2 / ((N:ℝ)*(N-1:ℝ))) * pairMass p x x ≤ obs w (beta L) a p (opposed L x (z^2) N p) := by
  by_cases he : ∃ C ∈ long p x, ∃ D ∈ long p x, D ≠ C
  · obtain ⟨C,hc,D,hd,hne⟩ := he
    refine le_trans ?_ (hl.pair_lower h a hc hd hne hx hz hz' hs)
    have hn : (2:ℝ) ≤ N := by exact_mod_cast h.two
    have hu : 0 < (N:ℝ)*(N-1:ℝ) := mul_pos (by linarith) (by linarith)
    rw [div_mul_eq_mul_div,div_le_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left (mass_cap p x h.two) (pow_nonneg hz.le 3)]
  have h₀ : pairMass p x x = 0 := by
    refine sum_eq_zero fun C hc => sum_eq_zero fun D hd => False.elim ?_
    exact he ⟨C,hc,D,(mem_erase.mp hd).2,(mem_erase.mp hd).1⟩
  rw [h₀,mul_zero]
  exact obs_nonnegative w a p (beta_pos L).le (event_nn L x (z^2) p)

theorem Prepared.uniform (hl : Prepared L z) (h : Fits w N) (a : Bool)
    (hx : 0 ≤ x) (hz : 0 < z) (hz' : z ≤ 1) (hs : 100000*z ≤ x^2/2000000) :
    z^3/2 * law N x x ≤ contribution w N (beta L) a (opposed L x (z^2)) := by
  have h₁ := mean_mono (fun p => hl.each h a p hx hz hz' hs)
  rw [mean_scale,div_mul_eq_mul_div,mul_div_assoc] at h₁
  exact h₁

theorem all_events (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) (hx : 0 < x) (hx' : x < 1/2)
    (hz : 0 < z) (hz' : z ≤ 1) (hs : 100000*z ≤ x^2/2000000) :
    ∀ᶠ L in atTop, z^3/16 * shape x x ≤ average L (beta L) r a (opposed L x (z^2)) := by
  have h₀ : 0 < shape x x := by
    have h₁ : 0 < 1-x-x := by linarith
    rw [shape,max_eq_right h₁.le];positivity
  have hm : Tendsto (fun n => law n x x) atTop (𝓝 (shape x x)) := mean_pair_limit hx.le hx.le
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hm.eventually (le_mem_nhds (half_lt_self h₀)))
  have he : Rapid fun L => average L (beta L) r a (opposed L x (z^2)) -
      regular L (beta L) r a (opposed L x (z^2)) :=
    good_enough a hr hr' (fun L => event_growth L x (z^2))
  filter_upwards [prepared hz,eventually_ge_atTop n,
    (total_limit hr hr').eventually (le_mem_nhds (half_lt_self one_pos)),
    he.tendsto.eventually (le_mem_nhds (show -(z^3/16 * shape x x) < 0 by
      exact neg_lt_zero.mpr (by positivity)))] with L hl hL ht hb
  rw [regular_eq L (beta_pos L).le r a (event_growth _ _ _)] at hb
  have hp := pool_mono (beta_pos L).le r
    (u := fun _ => z^3/2 * (shape x x / 2))
    (v := fun w => contribution w (pop w) (beta L) a (opposed L x (z^2)))
    (fun w => (mul_le_mul_of_nonneg_left (hn _ (hL.trans (pop_ge w))) (by positivity)).trans
      (hl.uniform rfl a hx.le hz hz' hs))
  rw [pool_const] at hp
  linarith only [hb,hp,mul_le_mul_of_nonneg_right ht
    (show 0 ≤ z^3*shape x x by positivity)]

end Cycles.Mark
