module

public import Cycles.Continuation

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

open MeasureTheory
variable {ν : ℝ}

theorem exponential_cos (hν : 0 < ν) (x : ℝ) :
    IntegrableOn (fun t => exp (-ν*t) * cos (t*x)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), exp (-ν*t) * cos (t*x)) = ν/(ν^2+x^2) := by
  let a : ℂ := ⟨-ν,x⟩
  have ha : a.re < 0 := neg_neg_of_pos hν
  have he (t : ℝ) : exp (-ν*t) * cos (t*x) = RCLike.re (Complex.exp (a*t)) := by
    rw [RCLike.re_to_complex,Complex.exp_re,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_zero,sub_zero,zero_add,mul_comm t x]
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  constructor
  · simp_rw [he];exact hi.re
  simp_rw [he]
  rw [integral_re hi,integral_exp_mul_complex_Ioi ha 0,RCLike.re_to_complex,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.div_re,Complex.normSq_apply]
  simp [a,sq]

theorem peak_laplace (hν : 0 < ν) (x : ℝ) :
    x * (∫ t in Set.Ioi (0:ℝ), exp (-ν*t) * cos (t*x)) = peak (ν⁻¹*x) := by
  rw [(exponential_cos hν x).2,peak]
  have hp : 0 < ν^2+x^2 := by positivity
  field_simp

theorem kernel_laplace (hν : 0 < ν) (L : ℕ) :
    kernel (vacuum L) (modes L) (values L) ν⁻¹ =
      ∫ t in Set.Ioi (0:ℝ), exp (-ν*t) * jet 0 L t := by
  let E := transition (values L)
  let w := weight (vacuum L) (modes L)
  have he (t : ℝ) : exp (-ν*t) * jet 0 L t =
      ∑ x, (w x * E x) * (exp (-ν*t) * cos (t * E x)) := by
    simp only [jet,sample,quadSum,Nat.cast_zero,zero_mul,zero_div,add_zero,
      Finset.mul_sum,E,w]
    exact sum_congr rfl fun x _ => by ring
  simp_rw [he]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun x _ => ?_
    rw [integral_const_mul,mul_assoc,peak_laplace hν]
  intro x _
  exact (exponential_cos hν (E x)).1.const_mul _

def limitingJet (t : ℝ) := limUnder atTop (fun L => jet 0 L t)

theorem fixed_kernel (hν : 0 < ν) :
    HasLimit (fun L => kernel (vacuum L) (modes L) (values L) ν⁻¹) := by
  simp only [kernel_laplace hν]
  refine ⟨_,tendsto_integral_of_dominated_convergence
    (F:=fun L t => exp (-ν*t) * jet 0 L t)
    (f:=fun t => exp (-ν*t) * limitingJet t) (fun t => 64 * exp (-ν*t)) ?_ ?_ ?_ ?_⟩
  · intro L
    exact (show Continuous (fun t => exp (-ν*t) * jet 0 L t) from
      (by have h : Continuous (jet 0 L) := continuous_iff_continuousAt.mpr
            fun t => (jet_deriv 0 L t).continuousAt
          fun_prop)).aestronglyMeasurable
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hν) 0).const_mul _
  · intro L
    apply Eventually.of_forall;intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((jet_bound 0 L _).trans (mass_bound L)) (exp_pos _).le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := all_times (le_of_lt (show (0:ℝ)<t from ht)) 0
  have hh : Tendsto (fun L => jet 0 L t) atTop (𝓝 (limitingJet t)) := by
    apply tendsto_nhds_limUnder;exact h
  exact hh.const_mul _

end Cycles.Optic
