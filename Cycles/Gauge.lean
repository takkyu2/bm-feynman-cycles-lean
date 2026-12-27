module

public import Cycles.Heat

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Matrix NormedSpace
variable {L : ℕ} {x y : State L} {b : Bit L}

theorem flux_step (h : Hop x y b) (φ : Edge L → ℝ) :
    flux φ y - flux φ x = φ b.1 * (1-2*(g x.spin b.1:ℝ)) := by
  unfold flux
  rw [← sum_sub_distrib,sum_eq_single b.1]
  · rw [← mul_sub]
    exact congrArg (φ b.1 * ·) (by exact_mod_cast (one_move h).2.2)
  · intro e _ he
    have hz : g y.spin e = g x.spin e := by
      have hh (j : Fin 4) : (e,j) ≠ b := fun h => he (congrArg Prod.fst h)
      simp [g,h.2.1,flip,hh]
    rw [hz,sub_self]
  · simp

def phase (φ : Edge L → ℝ) (x y : State L) :=
  Complex.exp (Complex.I * ((flux φ y - flux φ x : ℝ):ℂ))

@[simp] theorem phase_self (φ : Edge L → ℝ) (x : State L) : phase φ x x = 1 := by
  simp [phase]

theorem phase_prod (φ : Edge L → ℝ) (x y z : State L) :
    phase φ x y * phase φ y z = phase φ x z := by
  unfold phase
  rw [← Complex.exp_add,← mul_add,← Complex.ofReal_add]
  congr 3
  ring

theorem k_peierls (L : ℕ) (r : ℝ) (φ : Edge L → ℝ) (x y : State L) :
    peierls L r φ y x = phase φ x y * (K L r x y:ℂ) := by
  simp only [peierls,K,Matrix.of_apply,Complex.ofReal_sub,Complex.ofReal_sum,mul_sub,mul_sum]
  congr 1
  · by_cases h : x = y <;> simp [h]
  apply sum_congr rfl
  intro b _
  by_cases h : Hop x y b
  · simp [h,phase,flux_step h,mul_assoc]
    congr 1
    ring
  simp [h]

theorem power_phase (L : ℕ) (t r : ℝ) (φ : Edge L → ℝ) (n : ℕ) (x y : State L) :
    (((-t) • peierls L r φ)^n) y x =
      phase φ x y * ((((-t) • K L r)^n) x y:ℂ) := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · simp [h]
    simp [h,Ne.symm h]
  | succ n ih =>
    rw [pow_succ,pow_succ' ((-t) • K L r),Matrix.mul_apply,Matrix.mul_apply,
      Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [ih,Matrix.smul_apply,Matrix.smul_apply,k_peierls,Complex.real_smul,
      smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_mul,← phase_prod φ x z y]
    ring

theorem gauge_trace (L : ℕ) (t r : ℝ) (φ : Edge L → ℝ) :
    twistZ L t r φ = (Z L t r:ℂ) := by
  unfold twistZ Z Matrix.trace
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro s _
  have hi := Kernel.matrix_series_entry ((-t) • peierls L r φ) s s
  have hj := (Kernel.matrix_series_entry ((-t) • K L r) s s).map
    Complex.ofRealAm.toAddMonoidHom Complex.continuous_ofReal
  apply hi.unique
  refine hj.congr_fun fun n => ?_
  rw [power_phase,phase_self,one_mul]
  simp [Complex.real_smul]

theorem static_zero (L : ℕ) (t r : ℝ) (a : Bool) : helicity L t r a = 0 := by
  simp [helicity,gauge_trace]

theorem linear_source (x : State L) (a : Bool) (v : ℝ) : flux (source a v) x = v * pol a x := by
  simp [pol,flux,source,mul_sum,mul_ite,ite_mul]

def derivFactor (x y : State L) (a : Bool) := Complex.I * (pol a y - pol a x:ℝ)

theorem one_deriv (x y : State L) (r : ℝ) (a : Bool) (v : ℝ) :
    HasDerivAt (fun z : ℝ => peierls L r (source a z) y x)
      (derivFactor x y a * peierls L r (source a v) y x) v := by
  let d := derivFactor x y a
  have he (z : ℝ) : peierls L r (source a z) y x =
      Complex.exp (d*z) * (K L r x y:ℂ) := by
    rw [k_peierls,phase,linear_source,linear_source,← mul_sub,Complex.ofReal_mul]
    simp only [d,derivFactor]
    ring_nf
  simp_rw [he]
  have h := ((Complex.ofRealCLM.hasDerivAt (x:=v)).const_mul d).cexp.mul_const
    (K L r x y:ℂ)
  convert h using 1
  · rfl
  change d * (Complex.exp (d*v) * (K L r x y:ℂ)) =
    Complex.exp (d*v) * (d * ((1:ℝ):ℂ)) * (K L r x y:ℂ)
  rw [Complex.ofReal_one];ring

theorem sources (L : ℕ) (r : ℝ) (a : Bool) (x y : State L) :
    let f := fun z : ℝ => peierls L r (source a z) y x
    HasDerivAt f (-(current L r a y x)) 0 ∧ HasDerivAt (deriv f) (contact L r a y x:ℂ) 0 := by
  dsimp only
  have h : peierls L r (source a 0) y x = (K L r x y:ℂ) := by
    simp [k_peierls,phase,linear_source]
  constructor
  · convert one_deriv x y r a 0 using 1
    rw [h]
    simp only [current,Matrix.of_apply,derivFactor,Complex.ofReal_sub]
    ring
  rw [show deriv (fun z : ℝ => peierls L r (source a z) y x) =
    fun z => derivFactor x y a * peierls L r (source a z) y x from
    funext fun z => (one_deriv x y r a z).deriv]
  convert (one_deriv x y r a 0).const_mul (derivFactor x y a) using 1
  rw [h]
  simp only [contact,Matrix.of_apply,derivFactor,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  linear_combination -((pol a y - pol a x:ℝ):ℂ)^2 * (K L r x y:ℂ) * Complex.I_sq

end Cycles
