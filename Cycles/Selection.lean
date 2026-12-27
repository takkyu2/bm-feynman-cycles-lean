module

public import Cycles.Gauge
public import Cycles.Weight

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Matrix
variable {L : ℕ} {x y z : State L} {r t : ℝ} {D E : Set (Site L)} {O P : Op L} {k : ℤ}

theorem heat_block (t r : ℝ) (s : State L) (hx : x ∈ sector s) (hy : y ∉ sector s) :
    heat t (K L r) x y = 0 := by
  have h (n : ℕ) : (((-t) • K L r)^n) x y = 0 := by
    induction n generalizing x with
    | zero =>
      have hn : x ≠ y := fun h => hy (h ▸ hx)
      simp [hn]
    | succ n ih =>
      rw [pow_succ',Matrix.mul_apply]
      apply sum_eq_zero
      intro z _
      by_cases hz : z ∈ sector s
      · rw [ih hz,mul_zero]
      rw [Matrix.smul_apply,matrix_block hx hz,smul_zero,zero_mul]
  rw [heat,← (Kernel.matrix_series_entry _ _ _).tsum_eq]
  simp only [h,smul_zero,tsum_zero]

theorem heat_support (h : heat t (K L r) x y ≠ 0) : y ∈ sector x := by
  by_contra hy
  exact h (heat_block t r x (self_sector x) hy)

theorem LocalCharge.outside (h : LocalCharge D k O) (h₁ : O y x ≠ 0)
    (v : Site L) (hv : v ∉ halo D) : charge y v = charge x v := by
  obtain ⟨_,hn,hs⟩ := h x y h₁
  have he (w : Site L) (hw : w ∉ D) (a : Bool) : g y.spin (w,a) = g x.spin (w,a) := by
    have h' (i : Fin 4) := hs ((w,a),i) hw
    simp [g,h']
  have h₂ : v ∉ D := fun h => hv (Or.inl h)
  have h₃ (a : Bool) : v - axis a ∉ D := fun h => hv (Or.inr ⟨a,h⟩)
  simp only [charge,hn v h₂,div_formula,he v h₂]
  have hh (a : Bool) := he _ (h₃ a) a
  simp only [hh]

theorem local_selection {L : ℕ} (t r : ℝ) {D E : Set (Site L)} {k : ℤ} {O P : Op L}
    (hO : LocalCharge D k O) (hP : LocalCharge E (-k) P) (hk : k ≠ 0)
    (hsep : Disjoint (halo D) (halo E)) : expect t r (O * P) = 0 := by
  unfold expect
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  by_cases h : heat t (K L r) x y = 0
  · simp [h]
  have hc := (heat_support h).2
  rw [Matrix.mul_apply]
  suffices h₀ : ∑ z, O y z * P z x = 0 by rw [h₀,mul_zero]
  refine sum_eq_zero fun z _ => ?_
  by_cases ho : O y z = 0
  · rw [ho,zero_mul]
  by_cases hp : P z x = 0
  · rw [hp,mul_zero]
  have he : charge y = charge z := by
    funext v
    by_cases hd : v ∈ halo D
    · rw [hc,hP.outside hp v (Set.disjoint_left.mp hsep hd)]
    exact hO.outside ho v hd
  have hn := (hO z y ho).1
  rw [number_charge,number_charge,he,sub_self] at hn
  exact (hk hn.symm).elim

theorem oneBody_off (t r : ℝ) {i j : Site L} (hij : i ≠ j) :
    oneBody L t r i j = 0 := by
  rw [oneBody,Matrix.of_apply,expect]
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases h : heat t (K L r) x y = 0
  · simp [h]
  have hm := heat_support h
  have hb : bareField i j y x = 0 := by
    rw [bareField,Matrix.of_apply,ite_eq_right hij]
    split
    · next h =>
      obtain ⟨_,hs,hc⟩ := h
      have ht := congrFun hm.2 i
      have hp := hc i
      simp [hij] at hp
      rw [charge,charge,hs] at ht
      omega
    rfl
  rw [hb,mul_zero]

def onsite (t r : ℝ) (i : Site L) :=
  (∑ x, heat t (K L r) x x * (x.n i).val) / Z L t r

theorem oneBody_diag (t r : ℝ) (i : Site L) :
    oneBody L t r i i = (onsite t r i:ℂ) := by
  simp [oneBody,bareField,expect,onsite,mul_ite]

theorem onsite_le (ht : 0 ≤ t) (r : ℝ) (i : Site L) : 0 ≤ onsite t r i ∧ onsite t r i ≤ 21 := by
  have hp := Z_pos L r ht
  refine ⟨div_nonneg (sum_nonneg (fun x _ => mul_nonneg (heat_pos x ht _).le
    (Nat.cast_nonneg _))) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  rw [mul_comm,Z,Matrix.trace,sum_mul]
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (show ((x.n i).val:ℝ) ≤ 21 by
    exact_mod_cast (by omega : (x.n i).val ≤ 21)) (heat_pos x ht _).le

theorem mode_bound {L : ℕ} {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (u : Site L → ℂ)
    (hu : ∑ i, ‖u i‖^2 = 1) : ‖mode L t r u‖ ≤ 21 := by
  have hs (i : Site L) : ∑ j, star (u i) * oneBody L t r i j * u j =
      star (u i) * (onsite t r i:ℂ) * u i := by
    rw [sum_eq_single i,oneBody_diag]
    · intro j _ hj;rw [oneBody_off t r hj.symm];ring
    simp
  simp only [mode,hs]
  refine (norm_sum_le _ _).trans (le_trans ?_ (show ∑ i, 21 * ‖u i‖^2 ≤ 21 by
    rw [← mul_sum,hu,mul_one]))
  refine sum_le_sum fun i _ => ?_
  obtain ⟨hn,hm⟩ := onsite_le ht r i
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg ‖u i‖)]

end Cycles
