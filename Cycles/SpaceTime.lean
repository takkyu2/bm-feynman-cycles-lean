module

public import Cycles.Fields

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

theorem between [NeZero d] (h : n = 2*d) (i : Fin d) (hk : k = 2*i.val+1) :
    (↑k:Fin n) + east h i = west h i := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : k < n)]
  simp only [east,west]
  rw [show k+(n-1-i.val) = i.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem Ground.rp (hu : Ground n u) (h : n = 2*d) (hk : k < n) (ho : Odd k) (ht : 0 ≤ t) :
    |G u k t| ≤ Spin.spatial n k ∧
    |(skew (0:Fin n) *ᵥ u) ⬝ᵥ propagate (ringH n) (base n) t *ᵥ (skew (↑k:Fin n) *ᵥ u)| ≤
      |temporal n k| := by
  obtain ⟨l,hl⟩ := ho
  let i : Fin d := ⟨l,by omega⟩
  have : NeZero d := ⟨by omega⟩
  have he := between h i (show k = 2*i.val+1 from hl)
  have hz := hu.sandwich h ht (zed i) (Or.inl (zed_t _))
  rw [← west_z,← east_z] at hz
  have hy := hu.sandwich h ht (skew i) (Or.inr (skew_t _))
  rw [← west_y,← east_y] at hy
  constructor
  · have hh (s) : G u k s = correlation u (west h i) (east h i) s := by
      rw [G,← hu.translated 0 _ (east h i),he,zero_add,sym_corr]
    rw [← abs_of_pos (spatial_pos hk.le),← hu.initial hk,hh,hh,correlation,correlation,
      prop_zero,one_mulVec]
    exact hz
  have hh (s) :
      (skew (0:Fin n) *ᵥ u) ⬝ᵥ propagate (ringH n) (base n) s *ᵥ (skew (↑k:Fin n) *ᵥ u) =
      (skew (west h i) *ᵥ u) ⬝ᵥ propagate (ringH n) (base n) s *ᵥ (skew (east h i) *ᵥ u) := by
    rw [← shift_dot (east h i),hu.shift_velocity,zero_add]
    conv_lhs => arg 2;rw [mulVec_mulVec,← prop_commute _ _ _ (shift_h _).symm,
      ← mulVec_mulVec,hu.shift_velocity,he]
    exact prop_swap hu.gap.1 _ _ _ _
  have h₀ := hh 0
  rw [prop_zero,one_mulVec,hu.force hk] at h₀
  rw [hh,h₀,one_mulVec];exact hy

theorem Ground.bend (hu : Ground n u) (h : n = 2*d) (hk : k < n) (ho : Odd k) (ht : 0 ≤ t) :
    |G u k t - Spin.spatial n k| ≤ 4*|temporal n k| * t^2 := by
  have hn : (↑k:Fin n) ≠ 0 := by
    obtain ⟨l,hl⟩ := ho
    rw [Fin.natCast_eq_mk hk,ne_eq,Fin.ext_iff,Fin.val_zero];simp;omega
  have h₀ : (zed 0 *ᵥ u) ⬝ᵥ RForm.shifted (ringH n) (base n) (zed (↑k:Fin n) *ᵥ u) = 0 := by
    rw [hu.velocity,dotProduct_smul,fields_orthogonal _ hn,smul_zero]
  have h₁ := prop_bend hu.gap.1 (base n) _ _ ht h₀
  simp only [hu.velocity,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),hu.spatial hk,hu.force hk] at h₁
  have h₂ := h₁ (fun s hs => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hu.rp h hk ho hs).2 (by norm_num)) (by norm_num))
  unfold G correlation
  linarith only [h₂]

theorem distance_four {x y : ℝ} (h : |x| ≤ y) :
    0 ≤ y^4-x^4 ∧ y^4-x^4 ≤ 4*y^3 * |x-y| := by
  have hy := (abs_nonneg _).trans h
  have ha : x^2 ≤ y^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  have ht : 0 ≤ y^4-x^4 := by linarith only [pow_le_pow_left₀ (sq_nonneg x) ha 2]
  have hx := abs_le.mp h
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub]
  refine ⟨ht,?_⟩
  have hm : y^2-x^2 ≤ (y-x)*(2*y) := by linarith only [sq_nonneg (x-y)]
  have hb := mul_le_mul hm (show y^2+x^2 ≤ 2*y^2 by linarith only [ha])
    (by positivity) ((sub_nonneg.mpr ha).trans hm)
  linarith only [hb]

theorem Ground.space_time (hu : Ground n u) {m : ℕ} (hm : 1 ≤ m) (hn : n = 2*(m+1))
    (ho : Odd k) (hk : k ≤ m+1) (ht : 0 ≤ t) :
    0 ≤ Spin.spatial n k ^ 4 - G u k t ^ 4 ∧
      Spin.spatial n k ^ 4 - G u k t ^ 4 ≤ 64*Real.exp 1*t^2/(k:ℝ)^3 := by
  have hl : 1 ≤ k := ho.pos
  have hk' : k < n := by omega
  have hp := spatial_pos hk'.le
  have hx := distance_four (hu.rp hn hk' ho ht).1
  have hj : 0 < (k:ℝ) := by exact_mod_cast hl
  have hw : Spin.spatial n k ^ 4 ≤ Real.exp 1 / (k:ℝ) :=
    (spatial_four hm hn hk).2.trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le hj (by linarith))
  have hh := hu.bend hn hk' ho ht
  refine ⟨hx.1,hx.2.trans ?_⟩
  calc
    _ ≤ 4*Spin.spatial n k ^ 3 * (4*(4/(k:ℝ)^2*Spin.spatial n k)*t^2) := by
      refine mul_le_mul_of_nonneg_left (hh.trans ?_) (by positivity)
      gcongr;exact temporal_bound hl (by omega)
    _ = 64 * (Spin.spatial n k ^ 4) * t^2 / (k:ℝ)^2 := by ring
    _ ≤ 64 * (Real.exp 1 / (k:ℝ)) * t^2 / (k:ℝ)^2 := by gcongr
    _ = _ := by field_simp

end Cycles.Spin
