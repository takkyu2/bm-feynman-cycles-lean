module

public import Cycles.Variation

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Box

variable {X : Type*} [AddCommGroup X] [Fintype X] {m : ℕ} {u v : X}
  {A B R C D E : X → ℝ}

theorem charge_step (h : ℝ) (hm : 0 < m)
    (hr : Small (12/(m:ℝ)^2) (smooth u v m A - smooth u v m B - smooth u v m R)) :
    cost h (smooth u v (2*m) A) (smooth u v (2*m) B) (smooth u v (2*m) R) ≤
      cost h (smooth u v m A) (smooth u v m B) (smooth u v m R) +
        12/m * (tv u B + tv v A) := by
  let k := (12:ℝ) / (m:ℝ)^2
  have hk : 0 ≤ k := by unfold k; positivity
  let d := m • u
  let e := m • v
  have ha := two_halves d hr h hk
  have hb := two_halves' e (half_small (half_small hr d) d) h hk
  have hu : tv d (smooth u v m B) ≤ (m:ℝ)*tv u B :=
    (tv_step u _ m).trans (mul_le_mul_of_nonneg_left (tv_smooth _ _ _ hm B) (Nat.cast_nonneg _))
  have hv : tv e (half d (half d (smooth u v m A))) ≤ (m:ℝ)*tv v A :=
    (tv_half _ _ _).trans ((tv_half _ _ _).trans ((tv_step v _ m).trans
      (mul_le_mul_of_nonneg_left (tv_smooth _ _ _ hm A) (Nat.cast_nonneg _))))
  simp only [smooth_twice]
  refine hb.trans ((add_le_add ha (mul_le_mul_of_nonneg_left hv hk)).trans ?_)
  have hu' := mul_le_mul_of_nonneg_left hu hk
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add hu' le_rfl).trans_eq ?_)
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold k
  field_simp

omit [AddCommGroup X] [Fintype X] in
theorem terminal {a b r k : ℝ} (h : ℝ) (ha : |a| ≤ 3) (hb : |b| ≤ 3)
    (hr : |a-b-r| ≤ k) : -3*k ≤ localCost h a b r := by
  have hd : |a-b| ≤ 6 := (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by norm_num))
  have hw := mul_le_mul hd hr (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hw
  unfold localCost
  linarith only [(abs_le.mp hw).2,sq_nonneg (a+b-2*h),sq_nonneg (a-b-r)]

omit [AddCommGroup X] in
theorem global_terminal (h : ℝ) (ha : Small 3 A) (hb : Small 3 B)
    (hr : Small (12/(m:ℝ)^2) (A-B-R)) :
    -(36 * (Fintype.card X:ℝ)) / (m:ℝ)^2 ≤ cost h A B R := by
  refine le_trans ?_ (sum_le_sum (s := univ) fun x _ => terminal (r := R x) h (ha x) (hb x) (hr x))
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A real-space compensated-product inequality. The energy of a doubled
scale is controlled by costs at the preceding scale and the two transverse
variations. Final errors use no regularity, Fourier transform or mean limit. -/
theorem compensate (u v : X) (h : ℝ) (ha : Small 3 A) (hb : Small 3 B)
    (hC : Small 1 C) (hD : Small 1 D) (hE : Small 1 E)
    (hr : A - B - R = diff u (diff u C) + diff u (diff v D) + diff v (diff v E)) :
    0 ≤ cost h A B R + 24 * (tv u B + tv v A) := by
  let w := tv u B + tv v A
  have hw : 0 ≤ w := add_nonneg (tv_nn _ _) (tv_nn _ _)
  let J := fun m => cost h (smooth u v m A) (smooth u v m B) (smooth u v m R)
  have hs (m : ℕ) (hm : 0 < m) : J (2*m) + 24/(↑(2*m:ℕ):ℝ)*w ≤ J m + 24/m*w := by
    have h₂ : J (2*m) ≤ J m + 12/(m:ℝ)*w :=
      charge_step h hm (residual u v hm hC hD hE hr)
    push_cast
    refine (add_le_add_left h₂ _).trans_eq ?_
    ring
  have hdy (j : ℕ) : J (2^j) + 24/(↑(2^j:ℕ):ℝ)*w ≤ cost h A B R + 24*w := by
    induction j with
    | zero => simp [J,smooth_one]
    | succ j ih =>
      rw [pow_succ']
      exact (hs _ (by positivity)).trans ih
  let Y := -(36 * (Fintype.card X:ℝ))
  have hl (j : ℕ) : Y / (↑(2^j:ℕ):ℝ)^2 ≤ cost h A B R + 24*w := by
    have hm : 0 < (2^j : ℕ) := by positivity
    have h₀ := global_terminal h (ha.smooth u v hm) (hb.smooth u v hm)
      (residual u v hm hC hD hE hr)
    exact h₀.trans ((le_add_of_nonneg_right (mul_nonneg (by positivity) hw)).trans (hdy j))
  have hx : Tendsto (fun j : ℕ => (↑(2^j:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  exact le_of_tendsto' (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hx).const_div_atTop Y) hl

end Cycles.Box
