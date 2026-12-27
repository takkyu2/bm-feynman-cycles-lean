module

public import Cycles.Descent

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

theorem Frame.found (hf : Frame H U d) (hs : Hᵀ = H) (he : H *ᵥ u = e • u)
    (hn : u ≠ 0) : e ∈ univ.image d := by
  by_contra h
  have hz (i : X) : d i ≠ e := fun hi => h (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  have hp := hf.norm_sum u
  simp only [hf.ortho hs he (hz _),zero_pow (by decide : 2 ≠ 0),sum_const_zero] at hp
  exact (sq_pos hn).ne hp

theorem Frame.expand (hf : Frame H U d) (v : X → ℝ) :
    ∑ i, (Uᵀ *ᵥ v) i • U.col i = v := by
  have hh : U *ᵥ (Uᵀ *ᵥ v) = v := by rw [mulVec_mulVec,hf.right,one_mulVec]
  refine Eq.trans ?_ hh
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col_apply,mulVec,dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq X] in
theorem eig_ortho (hs : Hᵀ = H) (hu : H *ᵥ u = e • u) (hv : H *ᵥ v = g • v)
    (hne : g ≠ e) : u ⬝ᵥ v = 0 := by
  have h := move H u v
  rw [hs,hu,hv,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp (by rw [sub_mul,sub_eq_zero.mpr h] : (g-e)*(u ⬝ᵥ v) = 0)).resolve_left
    (sub_ne_zero.mpr hne)

omit [DecidableEq X] in
theorem eig_pythagoras (hs : Hᵀ = H) (w : ℝ → X → ℝ) (hw : ∀ a, H *ᵥ w a = a • w a)
    (r : Finset ℝ) : (∑ a ∈ r, w a) ⬝ᵥ (∑ a ∈ r, w a) = ∑ a ∈ r, w a ⬝ᵥ w a := by
  rw [sum_dotProduct]
  refine sum_congr rfl fun a ha => ?_
  rw [dotProduct_sum,sum_eq_single_of_mem a ha]
  exact fun b _ hne => eig_ortho hs (hw a) (hw b) hne

theorem extend_bound (hs : Hᵀ = H)
    (hc : ∀ {v : X → ℝ} {e : ℝ}, H *ᵥ v = e • v → H *ᵥ (A *ᵥ v) = e • (A *ᵥ v))
    (hb : ∀ {v : X → ℝ} {e : ℝ}, H *ᵥ v = e • v → (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ e^2 * (v ⬝ᵥ v))
    (u : X → ℝ) : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) ≤ (H *ᵥ u) ⬝ᵥ (H *ᵥ u) := by
  obtain ⟨U,d,hf⟩ := RForm.split hs
  let z (i : X) := (Uᵀ *ᵥ u) i • U.col i
  let w (a : ℝ) := ∑ i ∈ univ.filter (fun i => d i = a), z i
  have hw (a : ℝ) : H *ᵥ w a = a • w a := by
    unfold w;rw [mulVec_sum,Finset.smul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold z;rw [mulVec_smul,hf.eigen,(mem_filter.mp hi).2,smul_comm]
  have hu : ∑ a ∈ univ.image d, w a = u :=
    (sum_fiberwise_of_maps_to (s:=univ) (g:=d) (t:=univ.image d)
      (fun i hi => mem_image_of_mem _ hi) z).trans (hf.expand u)
  suffices hh : (A *ᵥ (∑ a ∈ univ.image d, w a)) ⬝ᵥ (A *ᵥ (∑ a ∈ univ.image d, w a)) ≤
      (H *ᵥ (∑ a ∈ univ.image d, w a)) ⬝ᵥ (H *ᵥ (∑ a ∈ univ.image d, w a)) by rwa [hu] at hh
  simp only [mulVec_sum]
  rw [eig_pythagoras hs _ (fun a => hc (hw a)),eig_pythagoras hs (fun a => H *ᵥ w a)
    (fun a => by rw [hw,mulVec_smul,hw])]
  refine sum_le_sum fun a _ => (hb (hw a)).trans_eq ?_
  rw [hw,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

end Cycles.RForm
