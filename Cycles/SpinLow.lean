module

public import Cycles.Gap
public import Cycles.Rapid
public import Cycles.Chain

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix RForm Polar
variable {n L : ℕ} {a : ℝ}

theorem ground_gap [NeZero n] {v : Vec (Fin n)} (h : Ground n v) :
    Gap (ringH n) (base n) v (1/n) :=
  ⟨ising_sym _,h.2.1,h.2.2.2.1,one_div_pos.mpr (count_pos _),h.2.2.2.2.2⟩

theorem floor_eq (L : ℕ) : spinFloor L = (8*period L : ℕ) * base (L+5) := by
  have h : theta (L+5) 0 = Real.pi / (2 * period L) := by
    unfold theta mesh period
    ring
  rw [spinFloor,base,cosec,h,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem spin_ground (L : ℕ) :
    ∃ u : Word L → ℝ, (∀ x, 0 < u x) ∧ u ⬝ᵥ u = 1 ∧
      spinK L *ᵥ u = spinFloor L • u ∧
      (∀ x b, 1/5 ≤ u (flip x b) / u x ∧ u (flip x b) / u x ≤ 5) := by
  obtain ⟨v,hv⟩ := physical_ground (L+5)
  let u := tensor (rows L) (fun _ => v)
  have hu : ∀ x, 0 < u x := fun _ => prod_pos fun _ _ => hv.1 _
  have he : spinK L *ᵥ u = spinFloor L • u := by
    have h := row_eigen (L:=L) (v:=fun _ => v) (d:=fun _ => base (L+5))
      (fun _ => hv.2.2.2.1)
    rwa [floor_eq,← lines_card,← card_univ,← nsmul_eq_mul,← sum_const]
  refine ⟨u,hu,?_,he,fun x b => ?_⟩
  · unfold u
    rw [tensor_dot]
    simp only [hv.2.1,prod_const_one]
  rw [spin_eq] at he
  simpa only [ratio,turn_eq,flip] using ratio_bounds (along_bij L).1 hu he b x

theorem ratio_product (L : ℕ) (t : ℝ) :
    spinRatio L t = traceZ (ringH (L+5)) (base (L+5)) t ^ (8*period L) := by
  rw [spinRatio,spin_partition,floor_eq,traceZ,mul_pow,← Real.exp_nat_mul,mul_left_comm t]

theorem spin_lb (L : ℕ) (t : ℝ) : 1 ≤ spinRatio L t := by
  obtain ⟨v,hv⟩ := physical_ground (L+5)
  rw [ratio_product]
  exact one_le_pow₀ (traceZ_lower (ising_sym _) hv.2.1 hv.2.2.2.1 _)

def ringExcess (L : ℕ) (a : ℝ) :=
  traceZ (ringH (L+5)) (base (L+5)) (a*beta L) - 1

theorem ring_lb (L : ℕ) (a : ℝ) : 0 ≤ ringExcess L a := by
  obtain ⟨v,hv⟩ := physical_ground (L+5)
  exact sub_nonneg.mpr (traceZ_lower (ising_sym _) hv.2.1 hv.2.2.2.1 _)

theorem ring_decay (ha : 0 < a) : Rapid (fun L => ringExcess L a) := by
  refine (Rapid.exponential (a:=1) one_pos).dominated ?_
  filter_upwards [period_top.eventually (eventually_ge_atTop ((Real.log 2+1)/a))] with L hL
  refine ⟨ring_lb L a,?_⟩
  obtain ⟨v,hv⟩ := physical_ground (L+5)
  have h := (ground_gap hv).trace_ub (mul_pos ha (beta_pos L)).le
  have hc : (Fintype.card (Space (Fin (L+5))) : ℝ) = Real.exp (period L * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    simp [Space,period]
  rw [hc,← Real.exp_add] at h
  refine le_trans (sub_le_iff_le_add'.mpr h) (Real.exp_le_exp.mpr ?_)
  have hp : (0:ℝ) < period L := Nat.cast_pos.mpr (period_pos _)
  have he : -(a*beta L) * (1 / (↑(L+5:ℕ):ℝ)) = -a * (period L:ℝ)^2 := by
    change -(a*(period L:ℝ)^3)*(1/period L) = _
    field_simp
  rw [he]
  have hz := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hL) hp.le
  linarith only [hz]

theorem spin_decay (ha : 0 < a) : Rapid (fun L => spinRatio L (a*beta L) - 1) := by
  have hp : Rapid (fun L => ((8*period L:ℕ):ℝ) * ringExcess L a) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,pow_one,mul_assoc] using
      ((ring_decay ha).poly 1).const_mul 8
  have ht := Rapid.poly_exp (Eventually.of_forall fun L => ring_lb L a) hp
  simpa only [ringExcess,add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,
    add_sub_assoc,add_comm (1:ℝ),sub_add_cancel,ratio_product] using ht

end Cycles.Spin
