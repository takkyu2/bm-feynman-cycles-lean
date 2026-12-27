module

public import Cycles.Thin
public import Cycles.SeamLaw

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

theorem Integral.sum {α : Type} {S : Finset α} {f : α → Test N} {x : α → ℝ}
    (hf : ∀ i ∈ S, Integral w t a p (f i) (x i)) :
    Integral w t a p (fun v => ∑ i ∈ S, f i v) (∑ i ∈ S, x i) := by
  refine (hasSum_sum (s := S) (f := fun i => block w t a p (f i)) (a := x)
    fun i hi => hf i hi).congr_fun fun n => ?_
  simp only [block,Finset.mul_sum]
  conv_lhs => arg 2;ext;rw [sum_comm]
  rw [sum_comm]

theorem disp_mark (L : ℕ) (C : Finset (Fin N)) (v : Fin N → ℤ) :
    disp L (mark C) v = wind L v C / Real.sqrt (beta L) := by
  simp only [disp,tested,mark_mem,ite_mul,one_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,wind,width]
  ring

theorem disp_union (L : ℕ) (hd : Disjoint C D) (v : Fin N → ℤ) :
    disp L (mark (C ∪ D)) v = disp L (mark C) v + disp L (mark D) v := by
  simp only [disp_mark,wind,sum_union hd,add_div]

def product (w : Labels L) (a : Bool) (p : Perm N) (C D : Finset (Fin N)) :=
  (1/2:ℝ) * (second w a p (mark (C ∪ D)) - second w a p (mark C) - second w a p (mark D))

theorem product_integral (w : Labels L) (a : Bool) (p : Perm N) (hd : Disjoint C D) :
    Integral w (beta L) a p (fun v => disp L (mark C) v * disp L (mark D) v)
      (product w a p C D) := by
  have h (A : Finset (Fin N)) : Integral w (beta L) a p (fun v => disp L (mark A) v ^ 2)
      (second w a p (mark A)) := Integral.power w a p (beta_pos L).le (mark_bd A) 2
  rw [show (fun v => disp L (mark C) v * disp L (mark D) v) =
    fun v => 1/2 * (disp L (mark (C ∪ D)) v ^ 2 - disp L (mark C) v ^ 2 -
      disp L (mark D) v ^ 2) by funext v;rw [disp_union L hd];ring]
  exact (((h (C ∪ D)).sub (h C)).sub (h D)).scale _

theorem Accurate.product_close (hl : Accurate L m) (h : Fits w N) (a : Bool)
    (hc : C ∈ cycles p) (hd : D ∈ cycles p) (hne : D ≠ C) :
    |product w a p C D - (-diffusivity w N a * ((C.card:ℝ)*D.card) / ((N:ℝ)*(N-1:ℝ)))| ≤
      2*(1/(period L:ℝ)^m) := by
  have h₁ := abs_le.mp (hl h a (mark_bd C) (mark_orbit hc))
  have h₂ := abs_le.mp (hl h a (mark_bd D) (mark_orbit hd))
  have h₃ := abs_le.mp (hl h a (mark_bd _) (mark_union_orbit hc hd))
  have hu := mark_pair h a (split_orbits hc hd hne)
  rw [product,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hu]

theorem long_mem (h : C ∈ long p x) : C ∈ cycles p := (mem_filter.mp h).1

theorem cross_obs (w : Labels L) (a : Bool) (p : Perm N) (x y : ℝ) :
    obs w (beta L) a p (cross L x y N p) / beta L =
      ∑ C ∈ long p x, ∑ D ∈ (long p y).erase C, product w a p C D := by
  rw [← obs_div]
  have he : (fun v => cross L x y N p v / beta L) =
      fun v => ∑ C ∈ long p x, ∑ D ∈ (long p y).erase C,
        disp L (mark C) v * disp L (mark D) v := by
    funext v
    simp only [cross,Finset.sum_div,disp_mark,div_mul_div_comm,← sq,Real.sq_sqrt (beta_pos _).le]
  rw [he]
  apply Integral.eq
  refine Integral.sum fun C hc => Integral.sum fun D hd => ?_
  exact product_integral w a p
    (split_orbits (long_mem hc) (long_mem (mem_erase.mp hd).2) (mem_erase.mp hd).1)

theorem card_long (p : Perm N) (x : ℝ) : (long p x).card ≤ N := by
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  simp

end Cycles.Mark
