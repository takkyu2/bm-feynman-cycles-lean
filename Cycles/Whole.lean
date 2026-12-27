module

public import Cycles.Link
public import Cycles.AnyBasis

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

open Spin Mark Optic
variable {w w' : Labels L} {u v : Word L → ℝ}

theorem single_total (a : Bool) (z : Coord L) (i : Fin (L+5)) (t : ℝ) :
    atEdge a z i ⬝ᵥ propagate (spinK L) (spinFloor L) t *ᵥ totalField L a =
    ∑ j, correlation (vacuum L) i j t ^ 4 := by
  simp only [totalField,mulVec_sum,dotProduct_sum]
  rw [sum_eq_single z]
  · exact sum_congr rfl fun j _ => strand_corr _ _ _ _ _
  · intro y _ h
    exact sum_eq_zero fun j _ => strand_other _ z y h.symm _ _ _
  simp

theorem total_corr (L : ℕ) (a : Bool) (t : ℝ) :
    (totalField L a ⬝ᵥ propagate (spinK L) (spinFloor L) t *ᵥ totalField L a) / (2*volume L) =
      sample L (fun E => exp (-t*E)) := by
  have h := distance_sum (ground L) t (fun _ => 1) (by simp)
  simp only [one_mul] at h
  have hc : Fintype.card (Coord L) = period L := ZMod.card _
  conv_lhs => lhs;arg 1;rw [totalField]
  simp only [sum_dotProduct,single_total,h,sum_const,card_univ,hc,nsmul_eq_mul]
  rw [sample,quad_laplace (ground L) (frame L)]
  have hL := Polar.count_pos (L+5)
  rw [volume,period,Nat.cast_pow];field_simp

theorem total_polarization (a : Bool) (w : Labels L) :
    insertSpin w (totalField L a) =
      (2:ℝ) • (dipole L a *ᵥ lifted w) - (volume L:ℝ) • lifted w := by
  funext s
  by_cases h : s = liftSpin w s.spin
  · let x := s.spin
    rw [show s = liftSpin w x from h,insert_at,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
      dipole,mulVec_diagonal,lifted,insert_at,total_apply L a x w]
    simp only [smul_eq_mul];ring
  simp only [insertSpin,ite_eq_right h,lifted,Pi.sub_apply,Pi.smul_apply,dipole,
    mulVec_diagonal,mul_zero,smul_zero,sub_zero]

theorem inelastic (hp : Valid r p) (a : Bool) (w : Labels L) (f : ℝ → ℝ) :
    (∑ j, ((insertSpin w (totalField L a) ⬝ᵥ p.1.col j)^2 / (2*volume L)) *
      f (p.2 j-resting w r)) = sample L f := by
  refine finite_laplace (fun j => p.2 j-resting w r)
    (fun j => (insertSpin w (totalField L a) ⬝ᵥ p.1.col j)^2 / (2*volume L))
    (transition (values L)) (weight (vacuum L) (modes L)) ?_ f
  intro t ht
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [hp.frame.spectral,resting,lift_propagate w _ _ r _ ht]
  exact total_corr L a t

theorem line_value (hp : Valid r p) (a : Bool) (w : Labels L) (f : ℝ → ℝ) (h₀ : f 0 = 0) :
    2/(volume L:ℝ) * ∑ j, ((dipole L a *ᵥ p.1.col j) ⬝ᵥ lifted w)^2 *
      f (p.2 j-resting w r) = sample L f := by
  rw [← inelastic hp a w,Finset.mul_sum,total_polarization]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : p.2 j = resting w r
  · rw [h,sub_self,h₀,mul_zero,mul_zero,mul_zero]
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,
    hp.frame.ortho (K_symm _ _) (lifted_eigen w r) h,smul_zero,sub_zero,
    smul_eq_mul,dotProduct_comm (dipole L a *ᵥ p.1.col j),move (dipole L a),dipole_t]
  ring

end Cycles.Probe
