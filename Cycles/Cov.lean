module

public import Cycles.Relabel

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

open Equiv (swap)

def cov (w : Labels L) (a : Bool) (d e : Fin N → ℝ) :=
  response w N a d ⬝ᵥ response w N a e

theorem polar (w : Labels L) (a : Bool) (d e : Fin N → ℝ) :
    quad w a (d + e) = quad w a d + quad w a e + 2 * cov w a d e := by
  simp only [quad,cov,map_add,add_dotProduct,dotProduct_add,
    dotProduct_comm (response w N a e) (response w N a d)]
  ring

theorem change_cov (w : Labels L) (a : Bool) (p : Perm N) (d e : Fin N → ℝ) :
    cov w a (d ∘ p) (e ∘ p) = cov w a d e := by
  have h := polar w a (d ∘ p) (e ∘ p)
  rw [show d ∘ p + e ∘ p = (d+e) ∘ p from rfl,change_quad,change_quad,change_quad,polar] at h
  linarith only [h]

def m (w : Labels L) (N : ℕ) (a : Bool) :=
  if h : 0 < N then quad w a (tag (⟨0,h⟩ : Fin N)) else 0

def diffusivity (w : Labels L) (N : ℕ) (a : Bool) := m w N a * N / volume L

theorem tag_change (p : Perm N) (i : Fin N) : tag (p i) ∘ p = tag i := by
  funext j
  by_cases h : j = i
  · simp [tag,h]
  simp [tag,h,p.injective.ne h]

theorem diagonal (w : Labels L) (a : Bool) (i : Fin N) : quad w a (tag i) = m w N a := by
  have h : 0 < N := Fin.pos i
  let j : Fin N := ⟨0,h⟩
  have hi := tag_change (swap i j) i
  rw [Equiv.swap_apply_left] at hi
  rw [← hi,change_quad,m,dite_eq_left h]

theorem row_same (w : Labels L) (a : Bool) (i j k : Fin N) (hj : i ≠ j) (hk : i ≠ k) :
    cov w a (tag i) (tag k) = cov w a (tag i) (tag j) := by
  have ht := tag_change (swap j k) i
  have hu := tag_change (swap j k) j
  rw [Equiv.swap_apply_of_ne_of_ne hj hk] at ht
  rw [Equiv.swap_apply_left] at hu
  have hh := change_cov w a (swap j k) (tag i) (tag k)
  rwa [ht,hu,eq_comm] at hh

theorem tag_sum (N : ℕ) : ∑ i : Fin N, tag i = 1 := by
  funext i
  simp [tag,Finset.sum_apply,Pi.single_apply]

theorem row_zero (w : Labels L) (a : Bool) (i : Fin N) :
    ∑ j, cov w a (tag i) (tag j) = 0 := by
  simp only [cov,← dotProduct_sum,← map_sum,tag_sum,common,dotProduct_zero]

theorem cov_off (w : Labels L) (a : Bool) (i j : Fin N) (hij : i ≠ j) :
    cov w a (tag i) (tag j) = -m w N a / (N-1:ℝ) := by
  have hn : 2 ≤ N := by have := i.isLt;have := j.isLt;omega
  have hp : (1:ℝ) < N := by exact_mod_cast hn
  have h := row_zero w a i
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  rw [show cov w a (tag i) (tag i) = m w N a from diagonal _ _ i,
    sum_congr rfl (g := fun _ => cov w a (tag i) (tag j))
      (fun k hk => row_same w a i j k hij (mem_erase.mp hk).1.symm),
    sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at h
  rw [eq_div_iff (sub_pos.mpr hp).ne']
  linarith only [h]

theorem tag_sum_varied (w : Labels L) (N : ℕ) (a : Bool) :
    ∑ i : Fin N, varied a (tag i) (0 : Hall w N → ℝ) = varied a 1 (0 : Hall w N → ℝ) := by
  have he (x y : Hall w N) (j : Ticket L N) :
      ∑ i : Fin N, cond x y j * (phase a (tag i) (named x) j)^2 =
      cond x y j * (phase a 1 (named x) j)^2 := by
    cases j with
    | none => simp [phase,jump]
    | some z =>
      rcases z with ⟨b,k⟩
      rw [sum_eq_single k,kick_apply,kick_apply]
      · unfold kick;split_ifs <;> simp [tag]
      · intro i _ hi;rw [kick_apply];unfold kick;split_ifs <;> simp [tag,hi.symm]
      simp
  simp only [varied,Pi.zero_apply,sub_zero,zero_add]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => he x y j

theorem diffusivity_bounds (h : Fits w N) (a : Bool) :
    (1:ℝ)/2000000 ≤ diffusivity w N a ∧ diffusivity w N a ≤ 40 := by
  have hp : (0:ℝ) < volume L := Nat.cast_pos.mpr (vol_pos _)
  have hn := h.two
  have hm : (1:ℝ)/3889620 ≤ m w N a := by
    rw [← diagonal w a (⟨0,by omega⟩ : Fin N)]
    exact quad_tag h a _
  have he : (2:ℝ)*volume L ≤ N := by exact_mod_cast h.bounds.1
  rw [diffusivity,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N),he,hp]
  have hu := sum_le_sum (s := univ) fun (i : Fin N) _ => (minimum w a (tag i)).2 0
  simp only [diagonal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,tag_sum_varied] at hu
  rw [mul_comm (m w N a)]
  exact hu.trans (varied_upper a 1 h (by simp))

end Cycles.Mark
