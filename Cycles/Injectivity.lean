module

public import Cycles.Lehmann

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

open Real

theorem independent_exp (s : Finset ℝ) (c : ℝ → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ∑ e ∈ s, c e * exp (-t*e) = 0) :
    ∀ e ∈ s, c e = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    let d (e : ℝ) := c e * (exp (-e) - exp (-a))
    have hd : ∀ t : ℝ, 0 ≤ t → ∑ e ∈ s, d e * exp (-t*e) = 0 := by
      intro t ht
      have h₁ := h (t+1) (by linarith)
      have h₂ := h t ht
      have hb : (∑ e ∈ insert a s, d e * exp (-t*e)) = 0 := by
        conv_rhs =>
          rw [show (0:ℝ) = 0 - exp (-a) * 0 by ring]
          congr
          · rw [← h₁]
          · rw [← h₂]
        rw [Finset.mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        rw [show -(t+1)*e = -e+ -t*e by ring,exp_add]
        unfold d;ring
      rw [sum_insert ha,show d a = 0 by simp [d],zero_mul,zero_add] at hb
      exact hb
    have hz (e : ℝ) (he : e ∈ s) : c e = 0 := by
      have hh : exp (-e) - exp (-a) ≠ 0 := by
        rw [ne_eq,sub_eq_zero,exp_eq_exp,neg_inj]
        rintro rfl;exact ha he
      exact (mul_eq_zero.mp (ih d hd e he)).resolve_right hh
    have h₀ := h 0 le_rfl
    simp only [neg_zero,zero_mul,exp_zero,mul_one,sum_insert ha,sum_eq_zero hz,add_zero] at h₀
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact h₀
    exact hz _ he

theorem group_sum {Y : Type} [Fintype Y] (s : Finset ℝ) (d w : Y → ℝ)
    (hd : ∀ i, d i ∈ s) (f : ℝ → ℝ) :
    ∑ i, w i * f (d i) =
      ∑ e ∈ s, (∑ i ∈ univ.filter (fun i => d i = e), w i) * f e := by
  rw [← sum_fiberwise_of_maps_to (g:=d) (t:=s) (fun i _ => hd i)]
  refine sum_congr rfl fun e _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem finite_laplace {Y Z : Type} [Fintype Y] [Fintype Z] (a v : Y → ℝ) (b w : Z → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ∑ i, v i * exp (-t*a i) = ∑ j, w j * exp (-t*b j)) (f : ℝ → ℝ) :
    ∑ i, v i * f (a i) = ∑ j, w j * f (b j) := by
  let s := univ.image a ∪ univ.image b
  have ha (i : Y) : a i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hb (i : Z) : b i ∈ s := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  let c (e : ℝ) := (∑ i ∈ univ.filter (fun i => a i = e), v i) -
    (∑ j ∈ univ.filter (fun j => b j = e), w j)
  have hc : ∀ t : ℝ, 0 ≤ t → ∑ e ∈ s, c e * exp (-t*e) = 0 := by
    intro t ht
    have hh := h t ht
    rw [group_sum s a v ha (fun e => exp (-t*e)),group_sum s b w hb (fun e => exp (-t*e))] at hh
    simp only [c,sub_mul,sum_sub_distrib,hh,sub_self]
  rw [group_sum s a v ha f,group_sum s b w hb f]
  exact sum_congr rfl fun e he => congrArg (· * f e) (sub_eq_zero.mp (independent_exp s c hc e he))

end Cycles.RForm
