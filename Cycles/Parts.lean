module

public import Cycles.Room

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

variable (v : Hall w N → ℝ) (η : Word L)

theorem all_flip (v : Hall w N → ℝ) (η : Word L) (a : Bool) :
    ∑ X, near (portion v η) X ≤ 1764 * ∑ b, part v a 0 η b := by
  unfold near
  rw [sum_comm,Fintype.sum_prod_type (α₁ := Edge L) (α₂ := Fin 4),Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  have he := part_edge v a 0 η (e,0)
  simp only [ite_self] at he
  exact he.trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => part v a 0 η (e,i))
    (fun _ _ => part_nn _ _ _ _ _) (mem_univ 0)) (by norm_num))

theorem all_part (h : Fits w N) (a : Bool) :
    ∑ X, SpaceMix.all (portion v η) X ≤
      124467840*(volume L:ℝ)^2 * ∑ b, part v a 0 η b := by
  refine (comparison (size_full η h) (has w η) (portion v η)).trans
    ((mul_le_mul_of_nonneg_left (all_flip v η a) (by positivity)).trans_eq ?_)
  rw [volume,Nat.cast_pow];ring

theorem tagged_part (k : Fin N) (a : Bool) :
    (ways (liftSpin w η) N:ℝ) ≤ 777924 * ∑ b, part v a (tag k) η b := by
  have h (x : Site L) : flow (portion v η) (tag k) x (x+axis a) ≤
      1764 * ∑ b : Bool, ∑ i : Fin 4, part v a (tag k) η ((x,b),i) := by
    have he := part_edge v a (tag k) η ((x,a),0)
    simp only [ite_true] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine le_trans ?_ (single_le_sum (f := fun b => ∑ i, part v a (tag k) η ((x,b),i))
      (fun _ _ => sum_nonneg fun _ _ => part_nn _ _ _ _ _) (mem_univ a))
    exact single_le_sum (f := fun i => part v a (tag k) η ((x,a),i))
      (fun _ _ => part_nn _ _ _ _ _) (mem_univ 0)
  have hh := (tag_bound (portion v η) (has w η) a k).trans
    (sum_le_sum fun x _ => h x)
  rw [← Finset.mul_sum] at hh
  rw [Fintype.sum_prod_type (α₁ := Edge L) (α₂ := Fin 4),
    Fintype.sum_prod_type (α₁ := Site L) (α₂ := Bool)]
  linarith only [hh]

theorem part_upper (η : Word L) (a : Bool) (d : Fin N → ℝ)
    (h : ∀ i, |d i| ≤ 1) (b : Bit L) :
    part (0 : Hall w N → ℝ) a d η b ≤ (ways (liftSpin w η) N:ℝ) := by
  unfold part step point
  have hu (i) : (kick a d η b i)^2 ≤ 1 := by
    have hs : (d i)^2 ≤ 1 := by nlinarith [abs_le.mp (h i)]
    unfold kick
    split_ifs <;> simp [hs]
  have he (X : Room w N η) : (∑ i, ∑ Y : Room w N (flip η b),
      rate ⟨_,X⟩ ⟨_,Y⟩ (some (b,i)) *
        (portion (0 : Hall w N → ℝ) (flip η b) Y - portion (0 : Hall w N → ℝ) η X + kick a d η b i)^2) ≤ 1 := by
    have hh := sum_depart X (liftSpin w (flip η b)) b
    rw [ite_eq_left (complete_hops w η b)] at hh
    refine le_trans ?_ hh.le
    exact sum_le_sum fun i _ => sum_le_sum fun Y _ => mul_le_of_le_one_right
      (rate_nonneg _ _ _) (by simpa [portion] using hu i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,ways] using
    (sum_le_sum (s := univ) fun X _ => he X)

end Cycles.Mark
