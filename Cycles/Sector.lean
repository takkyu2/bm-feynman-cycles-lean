module

public import Cycles.Saturation

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

variable {L : ℕ} {r : ℝ} {s t : State L} {u : Bit L}

theorem g_cases (η : Word L) (e : Edge L) : g η e = 0 ∨ g η e = 1 := by
  unfold g
  split <;> simp

theorem div_formula (η : Word L) (x : Site L) :
    divG η x = ∑ a : Bool, (g η (x,a)-g η (x-axis a,a)) := by
  unfold divG
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp [inc,tip,sub_mul,sum_sub_distrib,ite_mul,← eq_sub_iff_add_eq]

theorem div_bounds (η : Word L) (x : Site L) : -2 ≤ divG η x ∧ divG η x ≤ 2 := by
  rw [div_formula,Fintype.sum_bool]
  have h₁ := g_cases η (x,true)
  have h₂ := g_cases η (x-axis true,true)
  have h₃ := g_cases η (x,false)
  have h₄ := g_cases η (x-axis false,false)
  omega

theorem charge_bounds (s : State L) (x : Site L) :
    -6 ≤ charge s x ∧ charge s x ≤ 19 := by
  have h := div_bounds s.spin x
  unfold charge
  omega

theorem full_bounds (h : penalty s = 0) (x : Site L) :
    2 ≤ (s.n x).val ∧ (s.n x).val ≤ 21 := by
  have hq := (penalty_zero h x).2.2.2
  have hf := bounds_fill s.label x
  have hd := div_bounds s.spin x
  unfold charge at hq
  omega

theorem fill_fits (w : Labels L) (η : Word L) (x : Site L) :
    2 ≤ 4 + fill w x - divG η x ∧ 4 + fill w x - divG η x ≤ 21 := by
  have hf := bounds_fill w x
  have hd := div_bounds η x
  omega

def liftSpin (w : Labels L) (η : Word L) : State L where
  label := w
  spin := η
  n x := ⟨(4 + fill w x - divG η x).toNat,by have := fill_fits w η x;omega⟩

theorem lift_charge (w : Labels L) (η : Word L) : charge (liftSpin w η) = fill w := by
  funext x
  have hf := fill_fits w η x
  simp only [charge,liftSpin]
  omega

theorem ext_state (hw : t.label = s.label) (hc : charge t = charge s)
    (hs : t.spin = s.spin) : t = s := by
  have hn : t.n = s.n := by
    funext x
    have h := congrFun hc x
    rw [charge,charge,hs] at h
    apply Fin.ext
    omega
  cases s; cases t; cases hw;cases hn;cases hs;rfl

theorem recover (h : penalty s = 0) : liftSpin s.label s.spin = s :=
  ext_state rfl ((lift_charge s.label s.spin).trans
    (funext fun x => (penalty_zero h x).2.2.2.symm)) rfl

theorem hop_of (hw : t.label = s.label) (hc : charge t = charge s)
    (ht : t.spin = flip s.spin u) : Hop s t u := by
  refine ⟨hw,ht,fun x => ?_⟩
  have h := congrFun hc x
  rw [charge,charge,ht] at h
  linarith only [h,div_flip s.spin u x]

theorem flip_back (η : Word L) (b : Bit L) : flip (flip η b) b = η := by
  funext i
  by_cases h : i = b <;> simp [flip,h]

theorem Hop.rev (h : Hop s t u) : Hop t s u := by
  apply hop_of h.1.symm (one_move h).1.symm
  rw [h.2.1,flip_back]

theorem Hop.ne (h : Hop s t u) : s ≠ t := by
  rintro rfl
  have he := congrFun h.2.1 u
  simp [flip] at he

theorem Hop.unique {t' : State L} (h : Hop s t u) (h' : Hop s t' u) : t = t' :=
  ext_state (h.1.trans h'.1.symm) ((one_move h).1.trans (one_move h').1.symm)
    (h.2.1.trans h'.2.1.symm)

theorem complete_hops (w : Labels L) (η : Word L) (u : Bit L) :
    Hop (liftSpin w η) (liftSpin w (flip η u)) u :=
  hop_of rfl (by rw [lift_charge,lift_charge]) rfl

theorem penalty_congr (hw : t.label = s.label) (hc : charge t = charge s) :
    penalty t = penalty s := by simp [penalty,penaltyAt,mismatch,hw,hc]

theorem bare_congr (hw : t.label = s.label) (hc : charge t = charge s) (r : ℝ) :
    bare t r = bare s r := by simp only [bare,total_particles,hw,hc,penalty_congr hw hc]

def valAt (w : Labels L) (r : ℝ) := bare (liftSpin w (fun _ => true)) r

theorem bare_lift (w : Labels L) (η : Word L) (r : ℝ) : bare (liftSpin w η) r = valAt w r := by
  unfold valAt
  exact bare_congr (s := liftSpin w (fun _ => true)) (t := liftSpin w η) rfl
    ((lift_charge w η).trans (lift_charge w (fun _ => true)).symm) r

theorem optimal_labels (L : ℕ) {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) :
    ∃ w : Labels L, ∀ η : Word L, penalty (liftSpin w η) = 0 ∧
      bare (liftSpin w η) r ≤ (volume L:ℝ) * bottom r + 1 := by
  obtain ⟨k,⟨hl,hu⟩,hk⟩ := Tile.approx hr hr' L
  obtain ⟨w,hw⟩ := Tile.realize hl hu
  refine ⟨w,fun η => ?_⟩
  obtain ⟨hp,he⟩ := (show Tile.Matches k w from hw).value (liftSpin w η) rfl (lift_charge w η) r
  exact ⟨hp,he.le.trans hk⟩

theorem K_symm (L : ℕ) (r : ℝ) : (K L r).IsSymm := by
  ext s t
  simp only [Matrix.transpose_apply,K,Matrix.of_apply]
  congr 1
  · split_ifs with h h' <;> first | rfl | simp_all
  apply sum_congr rfl
  intro b _
  simp only [show Hop t s b ↔ Hop s t b from ⟨Hop.rev,Hop.rev⟩]

end Cycles
