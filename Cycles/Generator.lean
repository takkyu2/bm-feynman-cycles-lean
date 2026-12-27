module

public import Cycles.Duo

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Reflect

open Matrix RForm
open scoped Matrix.Norms.Operator

variable {X Y : Type} [DecidableEq Y]
variable {e : X ≃ (Y × Y)} {M N : Matrix X X ℝ} {t : ℝ}

def pair (e : X ≃ (Y × Y)) (A : Matrix Y Y ℝ) := duo e A 1 + duo e 1 A

def Generator (e : X ≃ (Y × Y)) (M : Matrix X X ℝ) :=
  ∃ A B, Cone e B ∧ M = pair e A + B

theorem pair_add (e : X ≃ (Y × Y)) (A B : Matrix Y Y ℝ) :
    pair e (A+B) = pair e A + pair e B := by
  ext i j;simp only [pair,duo,of_apply,Matrix.add_apply];ring

namespace Generator

theorem local_term (e : X ≃ (Y × Y)) (A : Matrix Y Y ℝ) : Generator e (pair e A) :=
  ⟨A,0,Cone.zero _,(add_zero _).symm⟩

theorem crossing (h : Cone e M) : Generator e M :=
  ⟨0,M,h,by ext;simp [pair,duo]⟩

theorem add (h : Generator e M) (g : Generator e N) : Generator e (M+N) := by
  obtain ⟨A,B,hb,rfl⟩ := h
  obtain ⟨C,D,hd,rfl⟩ := g
  exact ⟨A+C,B+D,hb.add hd,by rw [pair_add];abel⟩

theorem sum {α : Type} (S : Finset α) {f : α → Matrix X X ℝ}
    (h : ∀ i ∈ S, Generator e (f i)) : Generator e (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact crossing (Cone.zero _)
  | @insert i S hi ih =>
    rw [sum_insert hi];exact (h i (mem_insert_self _ _)).add (ih (fun _ hx => h _ (mem_insert_of_mem hx)))

variable [Fintype X] [DecidableEq X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem complete (e : X ≃ (Y × Y)) (A : Matrix Y Y ℝ) (ht : 0 < t) :
    Cone e (pair e A + t • duo e A A + t⁻¹ • (1 : Matrix X X ℝ)) := by
  have he : pair e A + t • duo e A A + t⁻¹ • (1 : Matrix X X ℝ) =
      t⁻¹ • duo e (1 + t • A) (1 + t • A) := by
    rw [← duo_one e]
    ext i j
    simp only [pair,duo,of_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    field_simp;ring
  rw [he];exact (Cone.square _ _).scale (by positivity)

theorem exp (h : Generator e M) (ht : 0 ≤ t) : Cone e (NormedSpace.exp (t • M)) := by
  obtain ⟨A,B,hb,he⟩ := h
  have hc : Continuous (fun x : ℝ => NormedSpace.exp (t • (M + x • duo e A A))) :=
    NormedSpace.exp_continuous.comp (f := fun x : ℝ => t • (M + x • duo e A A)) (by fun_prop)
  have hl := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  simp only [ContinuousWithinAt,zero_smul,add_zero] at hl
  refine Cone.closed hl ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hd := (((complete e A (show 0 < x from hx)).add hb).scale ht).exp
  rw [show pair e A + x • duo e A A + x⁻¹ • (1:Matrix X X ℝ) + B =
    M + x • duo e A A + x⁻¹ • (1:Matrix X X ℝ) by rw [he];abel,
    smul_add,smul_smul,Kernel.exp_shift] at hd
  have hu := hd.scale (inv_pos.mpr (Real.exp_pos (t*x⁻¹))).le
  rwa [inv_smul_smul₀ (Real.exp_pos _).ne'] at hu

end Generator
end Cycles.Reflect
