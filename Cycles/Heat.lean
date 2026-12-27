module

public import Cycles.Compression
public import Cycles.Sector

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Matrix NormedSpace
variable {L : ℕ} {x y : State L} {r t : ℝ}

def sector (s : State L) : Set (State L) :=
  {x | x.label = s.label ∧ charge x = charge s}

theorem self_sector (s : State L) : s ∈ sector s := ⟨rfl,rfl⟩
theorem in_sector {s : State L} (hx : x ∈ sector s) (hy : y ∈ sector s) : y ∈ sector x :=
  ⟨hy.1.trans hx.1.symm,hy.2.trans hx.2.symm⟩

theorem spin_inj (s : State L) : Set.InjOn State.spin (sector s) :=
  fun _ hx _ hy => ext_state (in_sector hy hx).1 (in_sector hy hx).2

theorem lift_inj (w : Labels L) : Function.Injective (liftSpin w) :=
  fun _ _ he => congrArg State.spin he

theorem matrix_block {s : State L} (hx : x ∈ sector s) (hy : y ∉ sector s) (r : ℝ) :
    K L r x y = 0 := by
  have he : x ≠ y := fun h => hy (h ▸ hx)
  have hn (b : Bit L) : ¬ Hop x y b :=
    fun h => hy ⟨h.1.trans hx.1,(one_move h).1.trans hx.2⟩
  simp [K,he,hn]

theorem entry {s : State L} (hx : x ∈ sector s) (hy : y ∈ sector s) (r t : ℝ) :
    ((-t) • K L r) x y =
    ((-t) • spinK L + (-t * bare s r) • (1:Matrix (Word L) (Word L) ℝ)) x.spin y.spin := by
  have hu (b : Bit L) : Hop x y b ↔ flip x.spin b = y.spin :=
    ⟨fun h => h.2.1.symm,fun h => hop_of (in_sector hx hy).1 (in_sector hx hy).2 h.symm⟩
  have hi := (spin_inj s).eq_iff hx hy
  simp only [K,diagonalK,spinK,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,
    of_apply,smul_eq_mul,hi,hu,bare_congr hx.1 hx.2 r]
  split <;> ring

theorem off_K (r : ℝ) (ht : 0 ≤ t) (x y : State L) (hne : x ≠ y) :
    0 ≤ ((-t) • K L r) x y := by
  simp only [K,Matrix.smul_apply,Matrix.of_apply,ite_eq_right hne,zero_sub,smul_eq_mul,neg_mul_neg]
  exact mul_nonneg ht (sum_nonneg (fun _ _ => by split <;> norm_num))

theorem off_spin (L : ℕ) (ht : 0 ≤ t) (d : ℝ) (η ξ : Word L) (hne : η ≠ ξ) :
    0 ≤ ((-t) • spinK L + d • (1:Matrix (Word L) (Word L) ℝ)) η ξ := by
  simp only [spinK,Matrix.smul_apply,Matrix.of_apply,ite_eq_right hne,zero_sub,smul_eq_mul,
    neg_mul_neg,Matrix.add_apply,Matrix.one_apply,mul_zero,add_zero]
  exact mul_nonneg ht (sum_nonneg (fun _ _ => by split <;> norm_num))

theorem heat_pos (s : State L) (ht : 0 ≤ t) (r : ℝ) : 0 < heat t (K L r) s s :=
  (Kernel.offdiag_exp (off_K r ht)).2 s

theorem spin_pos (η : Word L) (ht : 0 ≤ t) : 0 < heat t (spinK L) η η := by
  have h := off_spin L ht 0
  rw [zero_smul,add_zero] at h
  exact (Kernel.offdiag_exp h).2 _

theorem spinZ_pos (L : ℕ) (ht : 0 ≤ t) : 0 < spinZ L t :=
  sum_pos (fun η _ => spin_pos η ht) univ_nonempty

theorem upper_heat (hx : y ∈ sector x) (r : ℝ) (ht : 0 ≤ t) :
    heat t (K L r) x y ≤ Real.exp (-t*bare x r) * heat t (spinK L) x.spin y.spin := by
  have hh := Kernel.compress (spin_inj x)
    (A := (-t) • K L r)
    (fun _ hi _ hj => by rw [Matrix.smul_apply,matrix_block hi hj,smul_zero])
    (fun _ hi _ hj => entry hi hj r t) (off_spin L ht _) x (self_sector x) y hx
  rw [Kernel.exp_shift,Matrix.smul_apply,smul_eq_mul] at hh
  exact hh

theorem lifted_heat (w : Labels L) (η ξ : Word L) (r : ℝ) (ht : 0 ≤ t) :
    heat t (K L r) (liftSpin w η) (liftSpin w ξ) =
      Real.exp (-t*valAt w r) * heat t (spinK L) η ξ := by
  let s := liftSpin w (fun _ => true)
  have hm (z : Word L) : liftSpin w z ∈ sector s := by
    exact ⟨rfl,(lift_charge _ _).trans (lift_charge _ _).symm⟩
  apply le_antisymm
  · have hh := upper_heat (in_sector (hm η) (hm ξ)) r ht
    rw [bare_lift] at hh
    exact hh
  have hh := Kernel.compress (lift_inj w).injOn
    (S := Set.univ) (A := (-t) • spinK L + (-t * bare s r) • (1:Matrix (Word L) (Word L) ℝ))
    (fun _ _ _ hj => (hj (Set.mem_univ _)).elim)
    (fun i _ j _ => (entry (hm i) (hm j) r t).symm)
    (off_K r ht) η (Set.mem_univ _) ξ (Set.mem_univ _)
  rw [Kernel.exp_shift,Matrix.smul_apply,smul_eq_mul] at hh
  exact hh

theorem Z_lower (w : Labels L) (r : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t*valAt w r) * spinZ L t ≤ Z L t r := by
  unfold spinZ Z Matrix.trace
  rw [mul_sum]
  refine Kernel.reindex_le (S:=Set.univ) (lift_inj w).injOn
    (fun _ h => (h (Set.mem_univ _)).elim) ?_ (fun x => (heat_pos x ht _).le)
  exact fun η _ => (lifted_heat w η η r ht).ge

theorem Z_pos (L : ℕ) (r : ℝ) (ht : 0 ≤ t) : 0 < Z L t r := by
  let w : Labels L := ⟨fun _ => 0,fun _ => 0,fun _ _ => 1⟩
  exact (mul_pos (Real.exp_pos _) (spinZ_pos _ ht)).trans_le (Z_lower w r ht)

theorem partition_lb (L : ℕ) (ht : 0 ≤ t) (hr : 1/2 < r) (hr' : r < 2/3) :
    Real.exp (-t*(volume L * bottom r + 1)) * spinZ L t ≤ Z L t r := by
  obtain ⟨w,hw⟩ := optimal_labels L hr hr'
  exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hw (fun _ => true)).2 (neg_nonpos.mpr ht))) (spinZ_pos _ ht).le)
    (Z_lower w r ht)

end Cycles
