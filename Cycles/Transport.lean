module

public import Cycles.Evolve

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

def evenPoint (n : ℕ) [NeZero n] (j : ℕ) := (↑(2*j) : Fin n)

theorem Ground.many_step (hu : Ground n u) (k : ℕ) (ht : 0 ≤ t) :
    t^2 * (G u 0 t - G u (2*k) t) ≤ 8 * (k:ℝ)^2 * G u 0 (t/2) := by
  let f (j : ℕ) := evolve u (evenPoint n j) t
  have ha (j : ℕ) : evenPoint n (j+1) = evenPoint n j + 2 := by
    unfold evenPoint;rw [mul_add,mul_one,Nat.cast_add,Nat.cast_ofNat]
  have hb (j : ℕ) : t^2 * ((f (j+1)-f j) ⬝ᵥ (f (j+1)-f j)) ≤ 16 * G u 0 (t/2) := by
    unfold f;rw [ha];exact hu.one_step _ ht
  have hx := sum_le_sum (s:=range k) fun j _ => hb j
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at hx
  have hh := finite_vec_cs (range k) fun j => f (j+1)-f j
  rw [sum_range_sub,card_range] at hh
  have he : t^2 * ((f k - f 0) ⬝ᵥ (f k - f 0)) ≤ (k:ℝ) * (k * (16 * G u 0 (t/2))) :=
    (mul_le_mul_of_nonneg_left hh (sq_nonneg t)).trans
    (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k))
  have hd : (f k-f 0) ⬝ᵥ (f k-f 0) = 2*(G u 0 t - G u (2*k) t) := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (f k) (f 0)]
    simp only [f,evolve_dot,hu.diag]
    simp only [evenPoint,mul_zero,Nat.cast_zero,G]
    ring
  rw [hd] at he
  linarith only [he]

theorem Ground.even_pair (hu : Ground n u) {a b : ℕ} (h : a ≤ b) (t : ℝ) :
    correlation u (evenPoint n a) (evenPoint n b) t = G u (2*(b-a)) t := by
  have he : evenPoint n b = evenPoint n (b-a) + evenPoint n a := by
    rw [evenPoint,evenPoint,evenPoint,← Nat.cast_add,← mul_add,Nat.sub_add_cancel h]
  rw [he]
  simpa only [zero_add,G,evenPoint] using hu.translated 0 (evenPoint n (b-a)) (evenPoint n a) t

theorem Ground.even_loss (hu : Ground n u) {a b m : ℕ} (ha : a < m) (hb : b < m)
    (ht : 0 ≤ t) :
    t^2 * (G u 0 t - correlation u (evenPoint n a) (evenPoint n b) t) ≤
      8 * (m:ℝ)^2 * G u 0 (t/2) := by
  have aux (k : ℕ) (h : k ≤ m) :
      t^2 * (G u 0 t - G u (2*k) t) ≤ 8 * (m:ℝ)^2 * G u 0 (t/2) := by
    refine (hu.many_step k ht).trans ?_
    have := hu.G_nonneg (t/2)
    gcongr
  rcases le_total a b with h|h
  · rw [hu.even_pair h];apply aux;omega
  rw [sym_corr,hu.even_pair h];apply aux;omega

end Cycles.Spin
