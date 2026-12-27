module

public import Cycles.SpatialMean

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

open Real
variable {m r : ℕ}

theorem Ground.mean_static (hu : Ground n u) (hr : 1 ≤ r) (hn : n = 2*(r+1))
    (hm : 2*m ≤ r+1) : evSum u 0 m ^ 4 ≤ 16 * (exp 1)^2 * m^7 := by
  have h := finite_cs (range m ×ˢ range m) (fun x => evCorr u 0 x.1 x.2)
  rw [sum_product,sum_product,card_product,card_range,Nat.cast_mul] at h
  have he : evSum u 0 m ^ 2 ≤ (m:ℝ)*m*(2*m*(2 * exp 1 * sqrt (m:ℝ))) :=
    h.trans (mul_le_mul_of_nonneg_left ((hu.sum_tri (by omega)).trans
      (mul_le_mul_of_nonneg_left (space_sum hr hn hm) (by positivity))) (by positivity))
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) he 2).trans_eq ?_
  simp only [mul_pow,sq_sqrt (Nat.cast_nonneg m)]
  ring

theorem Ground.mean_contract (hu : Ground n u) (m : ℕ) (ht : 0 ≤ t) :
    evSum u t m ≤ evSum u 0 m := by
  let z := ∑ a ∈ range m, zed (evenPoint n a) *ᵥ u
  have he (s : ℝ) : evSum u s m = z ⬝ᵥ propagate (ringH n) (base n) s *ᵥ z := by
    simp only [z,evSum,evCorr,correlation,mulVec_sum,sum_dotProduct,dotProduct_sum]
    rw [sum_comm]
  rw [he,he,prop_zero,one_mulVec]
  exact hu.gap.contract _ ht

theorem Ground.mean_relax (hu : Ground n u) (hm : 0 < m) (ht : 8*(m:ℝ) ≤ t) :
    G u 0 t ≤ evSum u 0 m / (m:ℝ)^2 + G u 0 (t/2) / 8 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hh (a b : ℕ) (ha : a ∈ range m) (hb : b ∈ range m) :
      G u 0 t - G u 0 (t/2)/8 ≤ evCorr u t a b := by
    have h₁ := hu.even_loss (mem_range.mp ha) (mem_range.mp hb) ht'.le
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
      (hu.G_nonneg (t/2))
    unfold evCorr
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht')
    linarith only [h₁,h₂]
  have ha := (sum_le_sum (s:=range m) fun a ha =>
    sum_le_sum (s:=range m) fun b hb => hh a b ha hb).trans (hu.mean_contract m ht'.le)
  simp only [sum_const,card_range,nsmul_eq_mul] at ha
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [ha]

end Cycles.Spin
