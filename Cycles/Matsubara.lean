module

public import Cycles.AnyBasis

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

theorem fourier_scalar (hν : 0 < ν) {n : ℕ} (hn : ν*t = n*(2*π)) (d : ℝ) :
    (∫ x in (0:ℝ)..t, cos (ν*x) * exp (-d*x)) = d*(1-exp (-d*t))/(d^2+ν^2) := by
  let F := fun x => exp (-d*x) * (ν*sin (ν*x) - d*cos (ν*x)) / (d^2 + ν^2)
  have der (x : ℝ) : HasDerivAt F (cos (ν*x)*exp (-d*x)) x := by
    have hu : HasDerivAt (fun y => ν*y) ν x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul ν
    have hv : HasDerivAt (fun y => -d*y) (-d) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-d)
    convert (hv.exp.mul ((hu.sin.const_mul ν).sub (hu.cos.const_mul d))).div_const
      (d^2 + ν^2) using 1
    rw [Pi.sub_apply]
    field_simp
    ring
  have hcos : cos (ν*t) = 1 := by rw [hn,cos_nat_mul_two_pi]
  have hsin : sin (ν*t) = 0 := by nlinarith only [sin_sq_add_cos_sq (ν*t),congrArg (·^2) hcos]
  have hc : Continuous (fun x => cos (ν*x) * exp (-d*x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (hc.intervalIntegrable _ _)]
  simp only [F,hcos,hsin,mul_zero,sin_zero,cos_zero,exp_zero];ring

theorem velocity_im (L : ℕ) (r : ℝ) (a : Bool) :
    (current L r a).map Complex.im = velocity L r a := by
  ext i j
  rw [Matrix.map_apply,current_eq,Complex.I_mul_im,Complex.ofReal_re]

theorem transition_sq (hp : Valid r p) (a : Bool) (i j : State L) :
    ((p.1ᵀ *ᵥ ((velocity L r a)ᵀ *ᵥ p.1.col i)) j)^2 = ‖Jentry p r a i j‖^2 := by
  change (p.1.col j ⬝ᵥ (velocity L r a)ᵀ *ᵥ p.1.col i)^2 = _
  rw [dotProduct_comm,← move,velocity_pair hp,current_sq hp,mul_pow,sub_sq_comm]

theorem transition_sum (hp : Valid r p) (a : Bool) (i : State L) (s : ℝ) :
    p.1.col i ⬝ᵥ (velocity L r a * heat s (K L r) * (velocity L r a)ᵀ) *ᵥ p.1.col i =
    ∑ j, exp (-s*p.2 j) * ‖Jentry p r a i j‖^2 := by
  rw [← mulVec_mulVec,← mulVec_mulVec,move (velocity L r a),hp.frame.heat,form_diag]
  exact sum_congr rfl fun j _ => by rw [transition_sq hp]

theorem current_correlation (hp : Valid r p) (a : Bool) (t s ν : ℝ) :
    cos (ν*s) * (trace (heat (t-s) (K L r) *
      (velocity L r a * heat s (K L r) * (velocity L r a)ᵀ)) / Z L t r) =
      ∑ i, ∑ j, (gibbs L t r (p.2 i) * ‖Jentry p r a i j‖^2) *
      (cos (ν*s) * exp (-(p.2 j-p.2 i)*s)) := by
  rw [hp.frame.heat,trace_spectral]
  simp only [transition_sum hp,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (exp _) (exp _),← exp_add,show -(t-s)*p.2 i+-s*p.2 j =
    -t*p.2 i+ -(p.2 j-p.2 i)*s by ring,exp_add,gibbs]
  ring

theorem scalar_term (L : ℕ) (r x y u : ℝ) (hν : 0 < ν) {n : ℕ} (hn : ν*t = n*(2*π)) :
    (∫ s in (0:ℝ)..t, (gibbs L t r x * u) * (cos (ν*s)*exp (-(y-x)*s))) =
    (gibbs L t r x - gibbs L t r y) * ((y-x)*u/((y-x)^2+ν^2)) := by
  have he : gibbs L t r x * exp (-(y-x)*t) = gibbs L t r y := by
    rw [gibbs,gibbs,div_mul_eq_mul_div,← exp_add,show -t*x + -(y-x)*t = -t*y by ring]
  rw [intervalIntegral.integral_const_mul,fourier_scalar hν hn,← he]
  ring

theorem integrated (hp : Valid r p) (a : Bool) (hν : 0 < ν) {n : ℕ} (hn : ν*t = n*(2*π)) :
    (∫ s in (0:ℝ)..t, cos (ν*s) * (trace (heat (t-s) (K L r) *
      (velocity L r a * heat s (K L r) * (velocity L r a)ᵀ)) / Z L t r)) =
    ∑ i, gibbs L t r (p.2 i) *
      (2 * ∑ j, (p.2 j-p.2 i) * ‖Jentry p r a i j‖^2 / ((p.2 j-p.2 i)^2+ν^2)) := by
  simp_rw [current_correlation hp]
  rw [intervalIntegral.integral_finsetSum]
  · have hh (i : State L) : ∀ j ∈ univ, IntervalIntegrable
        (fun s => (gibbs L t r (p.2 i) * ‖Jentry p r a i j‖^2) *
          (cos (ν*s) * exp (-(p.2 j-p.2 i)*s))) MeasureTheory.volume 0 t := by
      intro j _;apply Continuous.intervalIntegrable;fun_prop
    simp_rw [intervalIntegral.integral_finsetSum (hh _)]
    simp only [scalar_term L r _ _ _ hν hn,Finset.mul_sum]
    apply pair_reorder
    intro i j
    rw [current_sq hp,current_sq hp,dipole_pair p a j i,sub_sq_comm (p.2 i) (p.2 j)]
    ring
  intro i _
  apply Continuous.intervalIntegrable
  fun_prop

theorem heat_contact (hp : Valid r p) (t : ℝ) (a : Bool) :
    trace (heat t (K L r) * contact L r a) / Z L t r =
      ∑ i, gibbs L t r (p.2 i) * (p.1.col i ⬝ᵥ contact L r a *ᵥ p.1.col i) := by
  rw [hp.frame.heat,trace_spectral,Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [gibbs,div_mul_eq_mul_div]

end Cycles.Probe


namespace Cycles

open Matrix

theorem matsubara (L : ℕ) (t r : ℝ) (a : Bool) {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    (hn : ν*t = n*(2*Real.pi)) :
    let J := (current L r a).map Complex.im
    Probe.finite L t r a ν =
      (trace (heat t (K L r) * contact L r a) / Z L t r -
        ∫ s in (0:ℝ)..t, Real.cos (ν*s) *
          (trace (heat (t-s) (K L r) * (J * heat s (K L r) * Jᵀ)) / Z L t r)) / volume L := by
  dsimp only
  have hp := Probe.valid L r
  rw [Probe.velocity_im,Probe.integrated hp a hν hn,Probe.heat_contact hp,← sum_sub_distrib]
  simp only [Probe.finite,Probe.kubo,Nat.cast_ofNat,mul_sub]

end Cycles
