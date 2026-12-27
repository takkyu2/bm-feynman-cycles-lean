module

public import Cycles.Heat

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

variable {L : ℕ} {r t : ℝ}

theorem card_Labels (L : ℕ) :
    Fintype.card (Labels L) = (4^2*3^3)^(volume L) := by
  let e : Labels L ≃ ((Site L → Fin 4) × (Site L → Fin 4) × (Fin 3 → Site L → Fin 3)) :=
    ⟨fun l => (l.a,l.b,l.c),fun p => ⟨p.1,p.2.1,p.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod]
  simp only [Fintype.card_fun,Fintype.card_fin,card_site,mul_pow]
  rw [pow_right_comm 3,pow_right_comm 4 2, sq (4^volume L)]
  ring

theorem card_Bit (L : ℕ) : Fintype.card (Bit L) = 8*volume L := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,card_site];ring

theorem card_Word (L : ℕ) : Fintype.card (Word L) = (2^8)^volume L := by
  simp only [Word,Fintype.card_fun,card_Bit,Fintype.card_bool,pow_mul]

theorem card_State (L : ℕ) : Fintype.card (State L) = cellDim^(volume L) := by
  let e : State L ≃ (Labels L × (Site L → Fin 22) × Word L) :=
    ⟨fun s => (s.label,s.n,s.spin),fun p => ⟨p.1,p.2.1,p.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,card_Labels,card_Word]
  simp only [Fintype.card_fun,Fintype.card_fin,
    card_site,cellDim,mul_pow,mul_assoc]

theorem cell_pos : 0 < cellDim := by unfold cellDim; positivity

theorem diagonal_bound (s : State L) (ht : 0 ≤ t) (r : ℝ) :
    heat t (K L r) s s ≤ Real.exp (-t*bare s r) * spinZ L t :=
  (upper_heat (self_sector s) r ht).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun η : Word L => heat t (spinK L) η η)
      (fun η _ => (spin_pos η ht).le) (mem_univ _)) (Real.exp_pos _).le)

theorem partition_ub (L : ℕ) (ht : 0 ≤ t) (hr : 1/2 < r) (hr' : r < 2/3) :
    Z L t r ≤ (cellDim:ℝ)^(volume L) *
      (Real.exp (-t*(volume L * bottom r)) * spinZ L t) := by
  let a := Real.exp (-t*(volume L * bottom r)) * spinZ L t
  have he : (∑ _ : State L, a) = (cellDim:ℝ)^(volume L) * a := by
    rw [sum_const,card_univ,nsmul_eq_mul,card_State,Nat.cast_pow]
  refine le_trans ?_ he.le
  apply sum_le_sum
  intro s _
  have hw : 0 ≤ (penalty s:ℝ) := by exact_mod_cast penalty_nn s
  have hb : (volume L:ℝ) * bottom r ≤ bare s r := by linarith only [k_lower s hr hr',hw]
  exact (diagonal_bound s ht r).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr ht))) (spinZ_pos _ ht).le)

theorem one_bad (s : State L) (hw : penalty s ≠ 0)
    (ht : 0 ≤ t) (hr : 1/2 < r) (hr' : r < 2/3) :
    heat t (K L r) s s ≤ Real.exp (-51*t) * Z L t r := by
  have hw' : 1 ≤ (penalty s:ℝ) := by exact_mod_cast (by have := penalty_nn s;omega : 1 ≤ penalty s)
  have he : -t*bare s r ≤ -51*t + -t*(volume L * bottom r + 1) := by
    have h := mul_le_mul_of_nonneg_left (show 51+(volume L*bottom r+1) ≤ bare s r by
      linarith only [k_lower s hr hr',hw']) ht
    linarith only [h]
  refine (diagonal_bound s ht r).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (partition_lb _ ht hr hr') (Real.exp_pos _).le))
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (spinZ_pos _ ht).le

theorem bad_bound (L : ℕ) {t r : ℝ} (ht : 0 ≤ t) (hr : 1/2 < r) (hr' : r < 2/3) :
    0 ≤ badWeight L t r ∧
      badWeight L t r ≤ (cellDim:ℝ)^(volume L) * Real.exp (-51*t) := by
  have hz := Z_pos L r ht
  refine ⟨div_nonneg (sum_nonneg fun s _ => ?_) hz.le, (div_le_iff₀ hz).mpr ?_⟩
  · split
    · exact le_rfl
    exact (heat_pos s ht _).le
  have hh := sum_le_sum (s := (univ : Finset (State L)))
    (f := fun s => if penalty s = 0 then 0 else heat t (K L r) s s)
    (g := fun _ => Real.exp (-51*t) * Z L t r) fun s _ => by
      split
      · exact mul_nonneg (Real.exp_pos _).le hz.le
      exact one_bad s (by assumption) ht hr hr'
  rw [sum_const,card_univ,nsmul_eq_mul,card_State,Nat.cast_pow,← mul_assoc] at hh
  exact hh

theorem log_cell_bound (L : ℕ) (ht : 0 ≤ t) (hr : 1/2 < r) (hr' : r < 2/3) :
    -t*(volume L*bottom r + 1) + Real.log (spinZ L t) ≤ Real.log (Z L t r) ∧
    Real.log (Z L t r) ≤ volume L*Real.log cellDim - t*(volume L*bottom r) +
      Real.log (spinZ L t) := by
  have hs := spinZ_pos L ht
  have hc : (0:ℝ) < cellDim := Nat.cast_pos.mpr cell_pos
  have ha := Real.log_le_log (mul_pos (Real.exp_pos _) hs) (partition_lb L ht hr hr')
  have hb := Real.log_le_log (Z_pos L r ht) (partition_ub L ht hr hr')
  rw [Real.log_mul (Real.exp_pos _).ne' hs.ne',Real.log_exp] at ha
  rw [Real.log_mul (pow_pos hc _).ne' (mul_pos (Real.exp_pos _) hs).ne',Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' hs.ne',Real.log_exp] at hb
  exact ⟨ha,by linarith only [hb]⟩

end Cycles
