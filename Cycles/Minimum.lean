module

public import Cycles.Mixing
public import Cycles.Least

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

set_option synthInstance.maxSize 512
variable {d e : Fin N → ℝ} {u : Hall w N → ℝ}

abbrev StepIndex (w : Labels L) (N : ℕ) := Hall w N × Hall w N × Ticket L N
abbrev Field (w : Labels L) (N : ℕ) := StepIndex w N → ℝ

def sourceLine (w : Labels L) (N : ℕ) (a : Bool) :
    (Fin N → ℝ) →ₗ[ℝ] Field w N where
  toFun d := fun ⟨x,y,j⟩ => Real.sqrt (cond x y j) * phase a d (named x) j
  map_add' := by
    intro d e;funext z
    simp only [phase,Pi.add_apply,add_mul,sum_add_distrib,mul_add]
  map_smul' := by
    intro r d;funext z
    simp only [phase,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]
    ring

def gradient (w : Labels L) (N : ℕ) :
    (Hall w N → ℝ) →ₗ[ℝ] Field w N where
  toFun v := fun ⟨x,y,j⟩ => Real.sqrt (cond x y j) * (v y - v x)
  map_add' := by intro v u;funext z;simp only [Pi.add_apply];ring
  map_smul' := by intro r v;funext z;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem least_form (a : Bool) (d : Fin N → ℝ) (v : Hall w N → ℝ) :
    (sourceLine w N a d + gradient w N v) ⬝ᵥ (sourceLine w N a d + gradient w N v) =
      varied a d v := by
  rw [dotProduct,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,sourceLine,gradient,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← sq,← mul_add,mul_pow,Real.sq_sqrt (cond_nn x y j),add_comm (phase _ _ _ _)]

def response (w : Labels L) (N : ℕ) (a : Bool) : (Fin N → ℝ) →ₗ[ℝ] Field w N :=
  (Least.residual (sourceLine w N a) (gradient w N)).choose

def quad (w : Labels L) (a : Bool) (d : Fin N → ℝ) :=
  response w N a d ⬝ᵥ response w N a d

theorem minimum (w : Labels L) (a : Bool) (d : Fin N → ℝ) :
    (∃ f : Hall w N → ℝ, varied a d f = quad w a d) ∧
      ∀ f : Hall w N → ℝ, quad w a d ≤ varied a d f := by
  obtain ⟨⟨f,hf⟩,hm⟩ := (Least.residual (sourceLine w N a) (gradient w N)).choose_spec d
  refine ⟨⟨f,?_⟩,fun v => ?_⟩
  · rw [← least_form,hf]; rfl
  rw [← least_form];exact hm v

theorem quad_nn (w : Labels L) (a : Bool) (d : Fin N → ℝ) : 0 ≤ quad w a d := sq_nn _

theorem quad_upper (h : Fits w N) (a : Bool) (hd : ∀ i, |d i| ≤ 1) :
    quad w a d ≤ 40 * volume L :=
  ((minimum w a d).2 0).trans (varied_upper a d h hd)

theorem quad_tag (h : Fits w N) (a : Bool) (k : Fin N) :
    (1:ℝ) / 3889620 ≤ quad w a (tag k) := by
  obtain ⟨v,hv⟩ := (minimum w a (tag k)).1
  rw [← hv]; exact tag_lower a v h k

theorem quad_scale (w : Labels L) (a : Bool) (d : Fin N → ℝ) (r : ℝ) :
    quad w a (r • d) = r^2 * quad w a d := by
  rw [quad,quad,map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

end Cycles.Mark
