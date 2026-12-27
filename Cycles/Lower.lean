module

public import Cycles.Move
public import Cycles.Compensate

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

variable {L : ℕ} {r : ℝ}

@[simp] theorem card_site (L : ℕ) : Fintype.card (Site L) = volume L := by
  simp [Site,Coord,volume,period,ZMod.card,pow_two]

theorem period_pos (L : ℕ) : 0 < period L := by unfold period;omega
theorem vol_pos (L : ℕ) : 0 < volume L := pow_pos (period_pos _) _
theorem beta_pos (L : ℕ) : 0 < beta L := pow_pos (Nat.cast_pos.mpr (period_pos _)) _

theorem penal_nn (s : State L) (x : Site L) : 0 ≤ penaltyAt s x := by
  unfold penaltyAt
  positivity

theorem penalty_nn (s : State L) : 0 ≤ penalty s :=
  sum_nonneg fun x _ => penal_nn s x

theorem penalty_zero {s : State L} (h : penalty s = 0) (x : Site L) :
    diffZ true (A s.label) x = 0 ∧ diffZ false (B s.label) x = 0 ∧
    residue s.label x = 0 ∧ charge s x = fill s.label x := by
  have hx : penaltyAt s x ≤ 0 :=
    (single_le_sum (f := penaltyAt s) (fun y _ => penal_nn s y) (mem_univ x)).trans_eq h
  unfold penaltyAt at hx
  have ht := sq_nonneg (residue s.label x)
  have ha := abs_nonneg (diffZ true (A s.label) x)
  have hb := abs_nonneg (diffZ false (B s.label) x)
  have hc := abs_nonneg (mismatch s x)
  have h0 : residue s.label x ^ 2 = 0 := by omega
  exact ⟨abs_eq_zero.mp (by omega), abs_eq_zero.mp (by omega),
    sq_eq_zero_iff.mp h0, sub_eq_zero.mp (abs_eq_zero.mp (show |mismatch s x| = 0 by omega))⟩

theorem bounds_A (w : Labels L) (x : Site L) : 0 ≤ A w x ∧ A w x ≤ 3 := by
  unfold A;omega
theorem bounds_B (w : Labels L) (x : Site L) : 0 ≤ B w x ∧ B w x ≤ 3 := by
  unfold B;omega
theorem bounds_C (w : Labels L) (i : Fin 3) (x : Site L) : |C w i x| ≤ 1 := by
  rw [abs_le]; unfold C; omega
theorem bounds_fill (w : Labels L) (x : Site L) : 0 ≤ fill w x ∧ fill w x ≤ 15 := by
  obtain ⟨ha,hA⟩ := bounds_A w x
  obtain ⟨hb,hB⟩ := bounds_B w x
  unfold fill
  constructor
  · positivity
  nlinarith

theorem compensated_labels (w : Labels L) (h : ℝ) :
    0 ≤ ∑ x, (((A w x:ℝ)-h)*((B w x:ℝ)-h) + (residue w x:ℝ)^2/4 +
      24 * (|(diffZ false (B w) x:ℝ)| + |(diffZ true (A w) x:ℝ)|)) := by
  have hx := Box.compensate (axis (L:=L) false) (axis true) h
    (A := fun x => (A w x:ℝ)) (B := fun x => (B w x:ℝ))
    (R := fun x => (residue w x:ℝ))
    (C := fun x => (C w 0 x:ℝ)) (D := fun x => (C w 1 x:ℝ)) (E := fun x => (C w 2 x:ℝ))
    (fun x => by dsimp only; rw [abs_le]; exact_mod_cast (by have := bounds_A w x;omega : -3 ≤ A w x ∧ A w x ≤ 3))
    (fun x => by dsimp only; rw [abs_le]; exact_mod_cast (by have := bounds_B w x;omega : -3 ≤ B w x ∧ B w x ≤ 3))
    (fun x => by dsimp only; exact_mod_cast bounds_C w 0 x)
    (fun x => by dsimp only; exact_mod_cast bounds_C w 1 x)
    (fun x => by dsimp only; exact_mod_cast bounds_C w 2 x)
    (by funext x; simp [residue,diffZ,Box.diff])
  simpa only [Box.cost, Box.localCost, Box.tv, Box.diff, diffZ, Int.cast_sub, ← mul_sum,
    sum_add_distrib] using hx

theorem total_particles (s : State L) :
    (number s:ℝ) = ∑ x, ((charge s x:ℝ)+4) := by exact_mod_cast number_charge s

theorem local_lower (s : State L) (hr : 1/2 < r) (hr' : r < 2/3) (x : Site L) :
    bottom r + (1-r) * (((A s.label x:ℝ)-optimum r)*((B s.label x:ℝ)-optimum r) +
      (residue s.label x:ℝ)^2/4 +
      24 * (|(diffZ false (B s.label) x:ℝ)| + |(diffZ true (A s.label) x:ℝ)|)) ≤
    (A s.label x:ℝ)*B s.label x + 12*(penaltyAt s x:ℝ) - r*((charge s x:ℝ)+4) := by
  have hr0 : 0 < r := by linarith
  have hs : 0 < 1-r := by linarith
  have he : bottom r + (1-r) * (((A s.label x:ℝ)-optimum r)*
      ((B s.label x:ℝ)-optimum r)) =
      (A s.label x:ℝ)*B s.label x - r*((fill s.label x:ℝ)+4) := by
    unfold bottom optimum fill
    push_cast
    field_simp
    ring
  rw [mul_add,mul_add,← add_assoc,← add_assoc,he]
  have h₁ := mul_le_mul_of_nonneg_right (show 1-r ≤ 1/2 by linarith)
    (show 0 ≤ (24:ℝ) * (|(diffZ false (B s.label) x:ℝ)| +
      |(diffZ true (A s.label) x:ℝ)|) from by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show 1-r ≤ 48 by linarith)
    (show 0 ≤ (residue s.label x:ℝ)^2/4 from by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (mismatch s x:ℝ)) hr0.le
  have h₄ := mul_le_mul_of_nonneg_right (show r ≤ 12 by linarith) (abs_nonneg (mismatch s x:ℝ))
  unfold penaltyAt
  push_cast
  have h₅ := h₃.trans h₄
  unfold mismatch at *
  push_cast at h₅ ⊢
  linarith only [h₁,h₂,h₅]

/-- A margin of 52 per unit violation, valid before discarding any state. -/
theorem k_lower {L : ℕ} (s : State L) {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    (volume L:ℝ) * bottom r + 52 * penalty s ≤ bare s r := by
  have hx := sum_le_sum (s := univ) fun x _ => local_lower s hr hr' x
  rw [sum_add_distrib,sum_const,card_univ,card_site,nsmul_eq_mul,← mul_sum,
    sum_sub_distrib,← mul_sum,← total_particles] at hx
  conv_rhs at hx => rw [sum_add_distrib,← mul_sum,← Int.cast_sum]
  have ha := mul_nonneg (show 0 ≤ 1-r by linarith) (compensated_labels s.label (optimum r))
  unfold bare penalty
  linarith only [hx,ha]

end Cycles
