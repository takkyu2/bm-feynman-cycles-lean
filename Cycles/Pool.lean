module

public import Cycles.BlockMean
public import Cycles.Uniform

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Mark

open Rank Cycles.Path SpaceMix Matrix RForm

variable {L N : ℕ} {w : Labels L} {η : Word L} {a : Bool}

variable {t r b : ℝ} {m : ℕ} {F : Statistic}

def eligible (L : ℕ) :=
  (univ : Finset (Labels L)).filter (fun w => penalty (liftSpin w (fun _ => true)) = 0)

def fugacity (w : Labels L) (t r : ℝ) := Real.exp (-t * (valAt w r + spinFloor L))

def share (w : Labels L) (t r : ℝ) := fugacity w t r / Z L t r

def pool (L : ℕ) (t r : ℝ) (v : Labels L → ℝ) :=
  ∑ w ∈ eligible L, share w t r * v w

def contribution (w : Labels L) (N : ℕ) (t : ℝ) (a : Bool) (F : Statistic) :=
  mean N fun p => obs w t a p (F N p)

theorem share_pos (w : Labels L) (ht : 0 ≤ t) (r : ℝ) : 0 < share w t r :=
  div_pos (Real.exp_pos _) (Z_pos _ _ ht)

theorem eligible_sum (f : State L → ℝ) :
    ∑ w ∈ eligible L, ∑ η, f (liftSpin w η) =
      ∑ s, if penalty s = 0 then f s else 0 := by
  let e := fun p : Labels L × Word L => liftSpin p.1 p.2
  have hi : Function.Injective e :=
    fun _ _ h => Prod.ext (congrArg State.label h) (congrArg State.spin h)
  have hg := Fintype.sum_of_injective e hi
    (fun x => if penalty (e x) = 0 then f (e x) else 0)
    (fun s => if penalty s = 0 then f s else 0)
    (fun s hs => ite_eq_right fun h => hs ⟨(s.label,s.spin),Cycles.recover h⟩) (fun _ => rfl)
  rw [← hg,Fintype.sum_prod_type,eligible,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  have he (η : Word L) : penalty (liftSpin w η) =
      penalty (liftSpin w (fun _ => true)) :=
    penalty_congr rfl ((lift_charge w η).trans (lift_charge w _).symm)
  by_cases h : penalty (liftSpin w (fun _ => true)) = 0 <;>
    simp only [e,he,h,↓reduceIte,sum_const_zero]

theorem factor_lift (w : Labels L) (η : Word L) (t r : ℝ) (k : ℕ) :
    coeff (liftSpin w η) t r k = fugacity w t r * factor L t k := by
  rw [coeff,bare_lift,fugacity,factor,← mul_assoc,← Real.exp_add]
  congr 2;unfold base;ring

theorem coefficient_eq (h : Fits w N) (t r : ℝ) (a : Bool) (F : Statistic) (k : ℕ) :
    ∑ η, term (liftSpin w η) t r a F k =
    fugacity w t r * ((∑ p : Perm N, block w t a p (F N p) k) / (N.factorial:ℝ)) := by
  have ht (η : Word L) : term (liftSpin w η) t r a F k =
      fugacity w t r * factor L t k * Path.slice (liftSpin w η) N a F k := by
    rw [term,size_full η h,factor_lift]
  simp only [ht,Path.slice,block,Fintype.sum_sigma,
    ← Finset.mul_sum,← sum_div]
  rw [mul_assoc (fugacity _ _ _),mul_div_assoc (factor _ _ _),sum_comm]
  rfl

theorem sector_eq (h : Fits w N) (ht : 0 ≤ t) (r : ℝ) (a : Bool) (hF : Growth F b m) :
    ∑ η, value (liftSpin w η) t r a F = fugacity w t r * contribution w N t a F := by
  have ha := hasSum_sum (s := univ) (f := fun η => term (liftSpin w η) t r a F)
    (a := fun η => value (liftSpin w η) t r a F)
    (fun η _ => (summable_term _ ht r a hF).hasSum)
  have hb := hasSum_sum (s := univ) (f := fun p => block w t a p (F N p))
    (a := fun p => obs w t a p (F N p))
    (fun p _ => obs_sum a p w ht (show Moderate (F N p) b m from ⟨hF.1,hF.2 _ _⟩))
  rw [contribution,mean,order_eq]
  exact ha.unique (((hb.div_const _).mul_left _).congr_fun fun k => coefficient_eq h t r a F k)

theorem regular_eq (L : ℕ) (ht : 0 ≤ t) (r : ℝ) (a : Bool) (hF : Growth F b m) :
    regular L t r a F =
      pool L t r (fun w => contribution w (pop w) t a F) := by
  rw [regular,← eligible_sum,sum_div,pool]
  refine sum_congr rfl fun w _ => ?_
  rw [sector_eq (show Fits w (pop w) from rfl) ht r a hF,share,div_mul_eq_mul_div]

theorem const_contribution (h : Fits w N) (t : ℝ) (a : Bool) (c : ℝ) :
    contribution w N t a (fun _ _ _ => c) = spinRatio L t * c := by
  simp only [contribution,mean,order_eq,obs_const,← Finset.sum_mul,seam_mean h]
  rw [mul_assoc,mul_div_cancel_left₀ _ (by positivity)]

end Cycles.Mark
