module

public import Cycles.Walk

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank Matrix NormedSpace
variable {L N k : ℕ} {s x y : State L} {t r : ℝ}

theorem row_support (hx : x ∈ sector s) (hy : y ∉ sector s) : driver L x y = 0 := by
  have he : x ≠ y := fun h => hy (h ▸ hx)
  have hn (b : Bit L) : ¬ Hop x y b :=
    fun h => hy ⟨h.1.trans hx.1,(one_move h).1.trans hx.2⟩
  simp [driver,he,hn]

theorem driver_row (hx : x ∈ sector s) (y : State L) (t r : ℝ) :
    (t • driver L) x y =
      ((-t) • K L r + (t*(bare s r + shift L)) • (1:Matrix (State L) (State L) ℝ)) x y := by
  simp only [driver,K,diagonalK,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,bare_congr hx.1 hx.2 r]
  split <;> ring

theorem driver_powers (hx : x ∈ sector s) (y : State L) (t r : ℝ) (k : ℕ) :
    ((t • driver L)^k) x y =
      (((-t) • K L r + (t*(bare s r + shift L)) • (1:Matrix (State L) (State L) ℝ))^k)
        x y := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl fun z _ => ?_
    rw [← driver_row hx]
    by_cases hz : z ∈ sector s
    · rw [ih hz]
    simp only [Matrix.smul_apply,row_support hx hz,smul_zero,zero_mul]

theorem heat_sum (s : State L) (y : State L) (t r : ℝ) :
    HasSum (fun k => coeff s t r k * (driver L ^ k) s y) (heat t (K L r) s y) := by
  let d := t*(bare s r + shift L)
  have h := (Kernel.matrix_series_entry ((-t) • K L r +
    d • (1:Matrix (State L) (State L) ℝ)) s y).mul_left (Real.exp (-d))
  rw [Kernel.exp_shift,Matrix.smul_apply,smul_eq_mul,← mul_assoc,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,one_mul] at h
  refine h.congr_fun fun k => ?_
  dsimp only [d]
  rw [← driver_powers (self_sector s),smul_pow,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    coeff,neg_mul,div_eq_mul_inv]
  ring

theorem slice_sum (h : number s = N) (t r : ℝ) (a : Bool) :
    HasSum (fun k => coeff s t r k * slice s N a (fun _ _ _ => 1) k)
      (heat t (K L r) s s) := by
  simp only [projection h]
  exact heat_sum s s t r

theorem grand_sum (L : ℕ) (t r : ℝ) (a : Bool) :
    HasSum (layer L t r a (fun _ _ _ => 1)) (Z L t r) := by
  exact hasSum_sum (f := fun s k => coeff s t r k * slice s (number s) a (fun _ _ _ => 1) k)
    (a := fun s => heat t (K L r) s s) (s := univ) (fun _ _ => slice_sum rfl t r a)

theorem coeff_nonneg (s : State L) (ht : 0 ≤ t) (r : ℝ) (k : ℕ) :
    0 ≤ coeff s t r k := by unfold coeff; positivity

theorem slice_nonneg {F : Statistic} (s : State L) (N : ℕ) (a : Bool) (k : ℕ)
    (h : ∀ π : Perm N, ∀ X : Seats s N, ∀ w : Trail L N k, closed ⟨s,X⟩ π w ≠ 0 →
      0 ≤ F N π (travel a ⟨s,X⟩ w)) : 0 ≤ slice s N a F k := by
  refine div_nonneg (sum_nonneg fun π _ => sum_nonneg fun X _ =>
    sum_nonneg fun w _ => ?_) (by positivity)
  by_cases he : closed ⟨s,X⟩ π w = 0
  · rw [he,zero_mul]
  exact mul_nonneg (closed_nonneg _ _ _) (h π X w he)

theorem layer_pos (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool) {F : Statistic}
    (hf : ∀ N π d, 0 ≤ F N π d) (k : ℕ) :
    0 ≤ layer L t r a F k :=
  sum_nonneg fun s _ => mul_nonneg (coeff_nonneg s ht r k)
    (slice_nonneg _ _ _ _ fun _ _ _ _ => hf _ _ _)

theorem normalized (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool) :
    average L t r a (fun _ _ _ => 1) = 1 := by
  rw [average,(grand_sum _ _ _ _).tsum_eq,div_self (Z_pos _ _ ht).ne']

end Cycles.Path
