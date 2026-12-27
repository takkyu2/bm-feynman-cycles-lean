module

public import Cycles.Cov
public import Cycles.Census

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

variable {C D : Finset (Fin N)} {p : Perm N}

def mark (C : Finset (Fin N)) : Fin N → ℝ := ∑ i ∈ C, tag i

theorem mark_mem (C : Finset (Fin N)) (i : Fin N) : mark C i = if i ∈ C then 1 else 0 := by
  simp [mark,Finset.sum_apply,tag,Pi.single_apply]

theorem mark_bd (C : Finset (Fin N)) (i : Fin N) : |mark C i| ≤ 1 := by
  rw [mark_mem];split <;> norm_num

theorem mark_orbit (h : C ∈ cycles p) : mark C ∘ p = mark C := by
  funext i
  simp only [Function.comp_apply,mark_mem,cyclic h]

theorem split_orbits (hc : C ∈ cycles p) (hd : D ∈ cycles p) (h : D ≠ C) :
    Disjoint C D := by
  rw [disjoint_left]
  intro i hi hi'
  exact h ((of_mem hd hi').symm.trans (of_mem hc hi))

theorem cov_mark (w : Labels L) (a : Bool) (h : Disjoint C D) :
    cov w a (mark C) (mark D) = C.card * (D.card * (-m w N a / (N-1:ℝ))) := by
  have he (i : Fin N) (hi : i ∈ C) (j : Fin N) (hj : j ∈ D) :
      cov w a (tag i) (tag j) = -m w N a / (N-1:ℝ) :=
    cov_off w a i j fun e => disjoint_left.mp h hi (e ▸ hj)
  rw [cov,mark,mark,map_sum,map_sum,sum_dotProduct]
  conv_rhs => rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [dotProduct_sum]
  change (∑ j ∈ D, cov w a (tag i) (tag j)) = _
  rw [sum_congr rfl (g := fun _ => -m w N a / (N-1:ℝ))
    (fun j hj => he i hi j hj),sum_const,nsmul_eq_mul]

theorem scaled_cov (h : Fits w N) (a : Bool) (hd : Disjoint C D) :
    cov w a (mark C) (mark D) / volume L =
      -diffusivity w N a * ((C.card:ℝ)*D.card) / ((N:ℝ)*(N-1:ℝ)) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.two)
  rw [cov_mark w a hd,diffusivity]
  simp only [div_eq_mul_inv,mul_inv]
  have h₀ := mul_inv_cancel₀ hn.ne'
  linear_combination (m w N a * (volume L:ℝ)⁻¹ * C.card * D.card * (N-1:ℝ)⁻¹) * h₀

theorem mark_union (h : Disjoint C D) : mark (C ∪ D) = mark C + mark D := sum_union h

theorem mark_pair (h : Fits w N) (a : Bool) (hd : Disjoint C D) :
    quad w a (mark (C ∪ D))/volume L - quad w a (mark C)/volume L -
    quad w a (mark D)/volume L =
      2 * (-diffusivity w N a * ((C.card:ℝ)*D.card) / ((N:ℝ)*(N-1:ℝ))) := by
  rw [mark_union hd,polar,← scaled_cov h a hd];ring

theorem mark_union_orbit (hc : C ∈ cycles p) (hd : D ∈ cycles p) :
    mark (C ∪ D) ∘ p = mark (C ∪ D) := by
  funext i
  simp only [Function.comp_apply,mark_mem,mem_union,cyclic hc,cyclic hd]

end Cycles.Mark
