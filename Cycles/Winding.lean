module

public import Cycles.Travel

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank
variable {L N k : ℕ} {x : Named L N} {w : Trail L N k} {π : Perm N}

theorem all_long (π : Perm N) : long π 0 = cycles π := by
  apply filter_true_of_mem
  intro C hC
  obtain ⟨i,_,rfl⟩ := mem_image.mp hC
  have he : 0 < (orbit π i).card := card_pos.mpr ⟨i,orbit_self π i⟩
  simpa [cut] using he

theorem abs_winds (L : ℕ) (π : Perm N) (d : Fin N → ℤ) (u : ℝ) :
    ∑ C ∈ long π u, |wind L d C| ≤ ∑ i, |(d i:ℝ)| := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => abs_nonneg _)) ?_
  rw [← split_sum π (fun i => |(d i:ℝ)|)]
  refine sum_le_sum fun C _ => ?_
  rw [wind,abs_div,abs_of_nonneg (show (0:ℝ) ≤ period L from Nat.cast_nonneg _)]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast period_pos L)).trans
    (abs_sum_le_sum_abs _ _)

theorem single_bound (L : ℕ) (π : Perm N) (d : Fin N → ℤ) (u : ℝ) :
    |single L u N π d| ≤ (∑ i, |(d i:ℝ)|)^2 := by
  rw [single,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (abs_winds L π d u) 2)
  simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg
    (s := long π u) (f := fun C => |wind L d C|) (fun _ _ => abs_nonneg _)

theorem cross_bound (L : ℕ) (π : Perm N) (d : Fin N → ℤ) (u v : ℝ) :
    |cross L u v N π d| ≤ (∑ i, |(d i:ℝ)|)^2 := by
  rw [cross,sq]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_
    (mul_le_mul (abs_winds L π d u) (abs_winds L π d v)
      (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)))
  rw [sum_mul]
  refine sum_le_sum fun C _ => ?_
  rw [mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  simp only [abs_mul]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem cancel (a : Bool) (h : closed x π w ≠ 0) :
    cross L 0 0 N π (travel a x w) = -single L 0 N π (travel a x w) := by
  simp only [cross,single,all_long,← mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun C hC => ?_
  rw [sum_erase_eq_sub hC,total_wind a h]
  ring

theorem slice_congr (s : State L) (N : ℕ) (a : Bool) (k : ℕ) {F G : Statistic}
    (h : ∀ (π : Perm N) (X : Seats s N) (w : Trail L N k), closed ⟨s,X⟩ π w ≠ 0 →
      F N π (travel a ⟨s,X⟩ w) = G N π (travel a ⟨s,X⟩ w)) :
    slice s N a F k = slice s N a G k := by
  unfold slice
  congr 1
  refine sum_congr rfl fun p _ => sum_congr rfl fun X _ => sum_congr rfl fun w _ => ?_
  by_cases he : closed ⟨s,X⟩ p w = 0
  · rw [he,zero_mul,zero_mul]
  rw [h p X w he]

theorem slice_neg (s : State L) (N : ℕ) (a : Bool) (k : ℕ) (F : Statistic) :
    slice s N a (-F) k = -slice s N a F k := by
  simp only [slice,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_div]

theorem slice_cancel (s : State L) (N : ℕ) (a : Bool) (k : ℕ) :
    slice s N a (cross L 0 0) k = -slice s N a (single L 0) k := by
  rw [← slice_neg]
  exact slice_congr s N a k fun _ _ _ h => cancel a h

theorem layer_cancel (L : ℕ) (t r : ℝ) (a : Bool) (k : ℕ) :
    layer L t r a (cross L 0 0) k = -layer L t r a (single L 0) k := by
  simp only [layer,slice_cancel,mul_neg,sum_neg_distrib]

theorem IJ (L : ℕ) (t r : ℝ) (a : Bool) : I L t r a 0 + J L t r a 0 0 = 0 := by
  have he : layer L t r a (cross L 0 0) = fun k => -layer L t r a (single L 0) k :=
    funext (layer_cancel L t r a)
  rw [I,J,average,average,he,tsum_neg,neg_div,add_neg_cancel]

end Cycles.Path
