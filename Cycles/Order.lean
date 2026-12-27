module

public import Cycles.Gap

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
variable {X : Type} [Fintype X] [DecidableEq X] {H K : Matrix X X ℝ} {t : ℝ}

theorem heat_symm (h : Hᵀ = H) (t : ℝ) : (heat t H)ᵀ = heat t H := by
  obtain ⟨U,d,hu⟩ := RForm.split h
  rw [hu.heat,transpose_mul,transpose_transpose,transpose_mul,diagonal_transpose,mul_assoc]

theorem heat_form_nn (h : Hᵀ = H) (t : ℝ) (v : X → ℝ) :
    0 ≤ v ⬝ᵥ heat t H *ᵥ v := by
  obtain ⟨U,d,hu⟩ := RForm.split h
  rw [hu.heat,form_diag]
  exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem heat_mean (h : Hᵀ = H) (t : ℝ) (x y : X) :
    2*heat t H x y ≤ heat t H x x + heat t H y y := by
  have he : heat t H y x = heat t H x y := congrArg (fun M => M x y) (heat_symm h t)
  have hm := heat_form_nn h t (Pi.single x 1 - Pi.single y 1)
  simp only [sub_dotProduct,mulVec_sub,dotProduct_sub,single_dotProduct,one_mul,
    mulVec_single_one,col_apply,he] at hm
  linarith

theorem exp_tangent (x y : ℝ) :
    Real.exp x * (1+(y-x)) ≤ Real.exp y := by
  have h := Real.add_one_le_exp (y-x)
  rw [add_comm] at h
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add,add_sub_cancel])

theorem heat_lower (h : Kᵀ = K) (ht : 0 ≤ t) (v : X → ℝ) (hn : v ⬝ᵥ v = 1)
    (e : ℝ) (he : v ⬝ᵥ K *ᵥ v ≤ e) : Real.exp (-t*e) ≤ v ⬝ᵥ heat t K *ᵥ v := by
  obtain ⟨U,d,hu⟩ := RForm.split h
  rw [hu.2,form_diag] at he
  rw [hu.heat,form_diag]
  let m := fun i => ((Uᵀ *ᵥ v) i)^2
  have hs : ∑ i, m i = 1 := (hu.parseval _).trans hn
  have hm : ∑ i, d i * m i ≤ e := he
  calc
    _ ≤ Real.exp (-t*e) * (1 + (-t * ∑ i, d i * m i - -t*e)) :=
      le_mul_of_one_le_right (Real.exp_pos _).le
        (le_add_of_nonneg_right (sub_nonneg.mpr (mul_le_mul_of_nonpos_left hm (by linarith))))
    _ = ∑ i, Real.exp (-t*e) * (1 + (-t*d i - -t*e)) * m i := by
      simp only [mul_assoc,add_mul,one_mul,sub_mul,← mul_sum,sum_add_distrib,sum_sub_distrib,hs]
      ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (exp_tangent _ _) (sq_nonneg _)

theorem trace_heat_mono (h : Hᵀ = H) (k : Kᵀ = K) (ht : 0 ≤ t)
    (hk : ∀ v : X → ℝ, v ⬝ᵥ K *ᵥ v ≤ v ⬝ᵥ H *ᵥ v) :
    (heat t H).trace ≤ (heat t K).trace := by
  obtain ⟨U,d,hu⟩ := RForm.split h
  rw [hu.trace,← hu.traces]
  exact sum_le_sum fun i _ => heat_lower k ht _ (hu.unit i) _ ((hk _).trans_eq (hu.energy i))

theorem heat_scale (H : Matrix X X ℝ) (t c : ℝ) :
    heat t (c • H) = heat (t*c) H := by rw [heat,heat,smul_smul,neg_mul]

theorem heat_add (h : H*K = K*H) (t : ℝ) :
    heat t (H+K) = heat t H * heat t K := by
  rw [heat,smul_add]
  exact Matrix.exp_add_of_commute _ _ ((Commute.smul_left (show Commute H K from h) _).smul_right _)

theorem compare (h : Hᵀ = H) (k : Kᵀ = K) (hc : H*K = K*H)
    (hk : ∀ v : X → ℝ, v ⬝ᵥ K *ᵥ v ≤ v ⬝ᵥ H *ᵥ v) (ht : 0 ≤ t) :
    (heat t H).trace ≤ (heat (t/2) H * heat (t/2) K).trace := by
  rw [← heat_add hc,show heat t H = heat (t/2) ((2:ℝ) • H) by
    rw [heat_scale,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  refine trace_heat_mono (by rw [transpose_smul,h]) (by rw [transpose_add,h,k])
    (by positivity) fun v => ?_
  rw [add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul]
  linarith [hk v]

end Cycles.RForm
