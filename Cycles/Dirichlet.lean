module

public import Cycles.Conduct

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

variable (a : Bool) (d : Fin N → ℝ) (f : Hall w N → ℝ)

theorem ticket_sum (x : Hall w N) (b : Bit L) (i : Fin N) :
    (∑ y : Hall w N, cond x y (some (b,i)) *
      (f y - f x + phase a d (named x) (some (b,i)))^2) =
    weight w N x.1 * ratio x.1 b *
      point b (portion f x.1) (portion f (flip x.1 b)) (kick a d x.1 b) x.2 i := by
  rw [Fintype.sum_sigma,sum_eq_single (flip x.1 b)]
  · simp only [cond_rate,kick_apply,point,Finset.mul_sum,mul_assoc]
    rfl
  · intro ξ _ hn
    refine sum_eq_zero fun Y _ => ?_
    have hr : ¬ moves (named x) (named (⟨ξ,Y⟩ : Hall w N)) b i := fun h => hn h.1.2.1
    rw [cond_rate,rate,ite_eq_right hr,mul_zero,zero_mul]
  simp

theorem varied_row (x : Hall w N) :
    (∑ y : Hall w N, ∑ j, cond x y j *
      (f y - f x + phase a d (named x) j)^2) =
    ∑ b, ∑ i, weight w N x.1 * ratio x.1 b *
      point b (portion f x.1) (portion f (flip x.1 b)) (kick a d x.1 b) x.2 i := by
  rw [sum_comm,Fintype.sum_option,Fintype.sum_prod_type (α₁ := Bit L) (α₂ := Fin N)]
  have hn (y : Hall w N) : cond x y none * (f y - f x + phase a d (named x) none)^2 = 0 := by
    by_cases h : x = y
    · simp [phase,jump,h]
    rw [cond_none x y h,zero_mul]
  simp only [hn,sum_const_zero,zero_add,ticket_sum]

theorem split_form :
    varied a d f = ∑ η, weight w N η * ∑ b, ratio η b * part f a d η b := by
  rw [varied,Fintype.sum_sigma]
  refine sum_congr rfl fun η _ => ?_
  simp only [varied_row,Finset.mul_sum,part,step]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by simp only [mul_assoc]

theorem varied_lower :
    (∑ η, weight w N η * ∑ b, part f a d η b) ≤ 5 * varied a d f := by
  rw [split_form]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun η _ => sum_le_sum fun b _ => ?_
  have he := mul_le_mul_of_nonneg_left (ratio_bd η b).1
    (mul_nonneg (weight_nn w N η) (part_nn f a d η b))
  linarith only [he]

theorem varied_upper (h : Fits w N) (hd : ∀ i, |d i| ≤ 1) :
    varied a d (0 : Hall w N → ℝ) ≤ 40 * volume L := by
  rw [split_form]
  have hu (η : Word L) :
      weight w N η * ∑ b, ratio η b * part (0 : Hall w N → ℝ) a d η b ≤
      40 * volume L * (weight w N η * ways (liftSpin w η) N) := by
    have hk (b : Bit L) := mul_le_mul (ratio_bd η b).2 (part_upper (w := w) η a d hd b)
      (part_nn _ _ _ _ _) (show (0:ℝ) ≤ 5 by norm_num)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun b _ => hk b)
      (weight_nn w N η)).trans_eq ?_
    rw [sum_const,card_univ,card_Bit,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat];ring
  refine (sum_le_sum (s := univ) (fun η _ => hu η)).trans_eq ?_
  rw [← Finset.mul_sum,weight_sum h,mul_one]

theorem tag_lower (h : Fits w N) (k : Fin N) :
    (1:ℝ) / 3889620 ≤ varied a (tag k) f := by
  have hh := sum_le_sum (s := univ) fun η _ =>
    mul_le_mul_of_nonneg_left (tagged_part f η k a) (weight_nn w N η)
  rw [weight_sum h] at hh
  simp_rw [mul_left_comm (weight w N _) 777924] at hh
  rw [← Finset.mul_sum] at hh
  linarith only [hh,varied_lower a (tag k) f]

end Cycles.Mark
