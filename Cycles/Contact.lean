module

public import Cycles.Velocity

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

theorem contact_pair (hp : Valid r p) (a : Bool) (i : State L) :
    p.1.col i ⬝ᵥ contact L r a *ᵥ p.1.col i =
      2 * ∑ j, (p.2 j - p.2 i) * Pentry p a i j ^ 2 := by
  let v := p.1.col i
  let P := dipole L a
  let V := velocity L r a
  have h₁ : v ⬝ᵥ contact L r a *ᵥ v = 2 * ((P *ᵥ v) ⬝ᵥ (V *ᵥ v)) := by
    rw [contact_eq,sub_mulVec,dotProduct_sub,← mulVec_mulVec,← mulVec_mulVec,
      move (dipole L a),move (velocity L r a) v,dipole_t,velocity_t,neg_mulVec,
      neg_dotProduct,dotProduct_comm (velocity L r a *ᵥ v),sub_neg_eq_add,two_mul]
  rw [h₁]
  congr 1
  conv_lhs => arg 2;rw [← hp.frame.expand (V *ᵥ v)]
  rw [dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  change (P *ᵥ v) ⬝ᵥ ((p.1.col j ⬝ᵥ V *ᵥ v) • p.1.col j) = _
  have h₂ : (P *ᵥ v) ⬝ᵥ p.1.col j = Pentry p a i j := by
    rw [dotProduct_comm];exact dipole_pair p a j i
  rw [dotProduct_smul,smul_eq_mul,h₂]
  unfold V v
  rw [velocity_pair hp,dipole_pair p a j i];ring

def value (p : Basis L) (t r : ℝ) (a : Bool) (f : ℝ → ℝ) :=
  2/(volume L:ℝ) * ∑ i, gibbs L t r (p.2 i) *
    ∑ j, Pentry p a i j ^ 2 * f (p.2 j-p.2 i)

def profile (ν x : ℝ) := x * (ν^2/(x^2+ν^2))

theorem profile_scale (hν : 0 < ν) (x : ℝ) : profile ν x = ν * Optic.peak (ν⁻¹*x) := by
  rw [profile,Optic.peak]
  have hp : 0 < x^2+ν^2 := by positivity
  field_simp
  ring

theorem contact_sub (hν : 0 < ν) (x p : ℝ) :
    x*p^2 - x*(x^2*p^2)/(x^2+ν^2) = p^2 * profile ν x := by
  rw [profile]
  field_simp
  ring

theorem kubo_eq (hp : Valid r p) (t : ℝ) (a : Bool) (hν : 0 < ν) :
    kubo p t r a ν = value p t r a (profile ν) := by
  have he (i : State L) :
      p.1.col i ⬝ᵥ contact L r a *ᵥ p.1.col i -
      2 * (∑ j, (p.2 j - p.2 i) * ‖Jentry p r a i j‖^2 / ((p.2 j - p.2 i)^2 + ν^2)) =
      2 * (∑ j, Pentry p a i j ^ 2 * profile ν (p.2 j - p.2 i)) := by
    rw [contact_pair hp,← mul_sub,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by rw [current_sq hp,contact_sub hν]
  simp only [kubo,Nat.cast_ofNat,value,he]
  simp_rw [mul_left_comm (gibbs _ _ _ _) (2:ℝ)]
  rw [← mul_sum,div_mul_eq_mul_div]

theorem kubo_scaled (hp : Valid r p) (t : ℝ) (a : Bool) (hν : 0 < ν) :
    kubo p t r a ν = ν * value p t r a (fun x => Optic.peak (ν⁻¹*x)) := by
  rw [kubo_eq hp t a hν,value,value]
  simp only [profile_scale hν]
  rw [mul_left_comm ν]
  simp only [Finset.mul_sum,mul_left_comm ν]

end Cycles.Probe
