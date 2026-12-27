module

public import Cycles.Whole
public import Cycles.Bessel

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

open Spin Mark Optic
variable {w w' : Labels L} {u v : Word L → ℝ}

def excess (p : Basis L) (r : ℝ) (v : State L → ℝ) (g : ℝ → ℝ) :=
  ∑ i, (v ⬝ᵥ p.1.col i)^2 * g (p.2 i) -
  ∑ w ∈ eligible L, (v ⬝ᵥ lifted w)^2 * g (resting w r)

theorem excess_nn (hp : Valid r p) (v : State L → ℝ) {g : ℝ → ℝ}
    (hg : ∀ E, 0 ≤ g E) : 0 ≤ excess p r v g := by
  exact sub_nonneg.mpr (hp.frame.weighted_bessel (K_symm L r) (eligible L) lifted_dot
    (fun w => lifted_eigen w r) v g hg)

theorem gibbs_pos (L : ℕ) (ht : 0 ≤ t) (r E : ℝ) : 0 < gibbs L t r E :=
  div_pos (exp_pos _) (Z_pos L r ht)

theorem excess_abs (hp : Valid r p) (ht : 0 ≤ t) (v : State L → ℝ)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) (z : ℝ) :
    |excess p r v (fun E => gibbs L t r E * f (z-E))| ≤ excess p r v (gibbs L t r) := by
  have hm := excess_nn hp v (g:=fun E => gibbs L t r E - gibbs L t r E * f (z-E))
    (fun E => sub_nonneg.mpr (mul_le_of_le_one_right (gibbs_pos L ht _ _).le
      (abs_le.mp (hf _)).2))
  have ha := excess_nn hp v (g:=fun E => gibbs L t r E + gibbs L t r E * f (z-E))
    (fun E => by
      nlinarith only [mul_nonneg (gibbs_pos L ht r E).le (show 0 ≤ 1 + f (z-E) by
        linarith only [(abs_le.mp (hf (z-E))).1])])
  simp only [excess,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at hm ha ⊢
  exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hm]⟩

def unitAt (s : State L) : State L → ℝ := Pi.single s 1

theorem unit_at (s : State L) (u : State L → ℝ) : unitAt s ⬝ᵥ u = u s := by
  rw [unitAt,single_dotProduct,one_mul]

theorem mass_sum {Y : Type} (s : Finset Y) (V : Y → State L → ℝ) (g : Y → ℝ)
    (hn : ∀ i, V i ⬝ᵥ V i = 1) :
    (∑ x, ∑ i ∈ s, (unitAt x ⬝ᵥ V i)^2 * g i) = ∑ i ∈ s, g i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [unit_at,← Finset.sum_mul,sq]
  change (V i ⬝ᵥ V i) * g i = g i
  rw [hn,one_mul]

theorem excess_trace (hp : Valid r p) (ht : 0 ≤ t) :
    ∑ x, excess p r (unitAt x) (gibbs L t r) = 1 - total L t r := by
  simp only [excess,sum_sub_distrib]
  rw [mass_sum univ (fun i => p.1.col i) (fun i => gibbs L t r (p.2 i)) hp.frame.unit,
    mass_sum (eligible L) lifted (fun w => gibbs L t r (resting w r))
      (fun w => by rw [lifted_dot,ite_eq_left rfl])]
  congr 1
  simp only [gibbs,← sum_div,← hp.frame.trace]
  exact div_self (Z_pos _ _ ht).ne'

theorem dipole_sum (hp : Valid r p) (a : Bool) (v : State L → ℝ) :
    (∑ j, ((dipole L a *ᵥ p.1.col j) ⬝ᵥ v)^2) = ∑ x, (pol a x)^2 * (unitAt x ⬝ᵥ v)^2 := by
  have h (j : State L) : (dipole L a *ᵥ p.1.col j) ⬝ᵥ v =
      (dipole L a *ᵥ v) ⬝ᵥ p.1.col j := by
    rw [dotProduct_comm,move,dipole_t]
  simp only [h,hp.frame.norm_sum,unit_at]
  rw [dotProduct]
  exact sum_congr rfl fun x _ => by rw [dipole,mulVec_diagonal,← sq,mul_pow]

theorem dipole_mass (hp : Valid r p) (a : Bool) {Y : Type} (s : Finset Y)
    (V : Y → State L → ℝ) (g : Y → ℝ) :
    (∑ j, ∑ i ∈ s, ((dipole L a *ᵥ p.1.col j) ⬝ᵥ V i)^2 * g i) =
      ∑ x, (pol a x)^2 * ∑ i ∈ s, (unitAt x ⬝ᵥ V i)^2 * g i := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,dipole_sum hp,Finset.sum_mul]
  exact sum_congr rfl fun x _ => mul_assoc _ _ _

theorem excess_bound (hp : Valid r p) (ht : 0 ≤ t) (a : Bool) :
    (∑ j, excess p r (dipole L a *ᵥ p.1.col j) (gibbs L t r)) ≤
      (volume L:ℝ)^2 * (1 - total L t r) := by
  rw [← excess_trace hp ht]
  simp only [excess,sum_sub_distrib]
  rw [dipole_mass hp a univ (fun i => p.1.col i) (fun i => gibbs L t r (p.2 i)),
      dipole_mass hp a (eligible L) lifted (fun w => gibbs L t r (resting w r)),
      ← sum_sub_distrib,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_right
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (pol_bound a x) _
  exact excess_nn hp (unitAt x) (fun E => (gibbs_pos L ht r E).le)

end Cycles.Probe
