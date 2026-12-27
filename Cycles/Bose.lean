module

public import Cycles.Ticket

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Path

open Rank
variable {L N : ℕ} {x y : Named L N} {b : Bit L} {i : Fin N}

def root (x : Named L N) := Real.sqrt (ways x.1 N)
def bose (x y : Named L N) (j : Ticket L N) : ℝ := rate x y j * root y / root x

theorem root_pos (x : Named L N) : 0 < root x :=
  Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (ways_pos (size x.2)))

theorem root_sq (x : Named L N) : root x ^ 2 = ways x.1 N :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem amplitude (h : moves x y b i) :
    bose x y (some (b,i)) =
      (Real.sqrt ((x.1.n (dep x.1 b)).val * ((y.1.n (arr x.1 b)).val:ℝ)))⁻¹ := by
  set u := ((x.1.n (dep x.1 b)).val:ℝ)
  set v := ((y.1.n (arr x.1 b)).val:ℝ)
  have hu : 0 < u := Nat.cast_pos.mpr (departure h.1)
  have hv : 0 < v := Nat.cast_pos.mpr (by rw [gain h.1];omega)
  have hx := root_pos x
  have hy := root_pos y
  have hc : root y ^ 2 * v = root x ^ 2 * u := by
    rw [root_sq,root_sq]
    unfold u v
    exact_mod_cast ways_step h.1 (size x.2)
  rw [bose,rate,ite_eq_left h]
  change u⁻¹ * root y / root x = (Real.sqrt (u*v))⁻¹
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [inv_pow, Real.sq_sqrt (by positivity),div_pow,mul_pow,inv_pow]
  field_simp
  linarith

theorem balanced (x y : Named L N) (c : Ticket L N) : bose x y c = bose y x c := by
  cases c with
  | none =>
    by_cases he : x = y
    · rw [he]
    simp [bose,rate,he,Ne.symm he]
  | some z =>
    rcases z with ⟨b,i⟩
    by_cases h : moves x y b i
    · rw [amplitude h,amplitude (moves_back h),(returned h.1).1,(returned h.1).2,mul_comm]
    have hr : ¬ moves y x b i := fun hr => h (moves_back hr)
    simp [bose,rate,h,hr]

theorem relabel_comp (x : Named L N) (p q : Perm N) :
    relabel (relabel x p) q = relabel x (p*q) := rfl

@[simp] theorem relabel_id (x : Named L N) : relabel x 1 = x := rfl

def action (L : ℕ) (p : Perm N) : Equiv.Perm (Named L N) where
  toFun x := relabel x p
  invFun x := relabel x p⁻¹
  left_inv x := by simp [relabel_comp]
  right_inv x := by simp [relabel_comp]

theorem relabel_move (p : Perm N) :
    moves (relabel x p) (relabel y p) b i ↔ moves x y b (p i) := by
  have he : (fun j => y.2.val (p j)) =
      Function.update (fun j => x.2.val (p j)) i (arr x.1 b) ↔
      y.2.val = Function.update x.2.val (p i) (arr x.1 b) := by
    rw [funext_iff,funext_iff]
    conv_rhs => rw [p.surjective.forall]
    refine forall_congr' fun j => ?_
    by_cases hj : j = i
    · subst j;simp
    simp [hj,p.injective.ne hj]
  exact and_congr_right' (and_congr_right' he)

theorem relabel_rate (p : Perm N) (x y : Named L N) (b : Bit L) (i : Fin N) :
    rate (relabel x p) (relabel y p) (some (b,i)) = rate x y (some (b,p i)) := by
  simp only [rate,relabel_move]; rfl

theorem relabel_unchanged (p : Perm N) (x y : Named L N) :
    lifted L N (relabel x p) (relabel y p) = lifted L N x y := by
  have he : relabel x p = relabel y p ↔ x = y := (action L p).injective.eq_iff
  simp only [lifted,Matrix.of_apply,Fintype.sum_option,
    Fintype.sum_prod_type (α₁ := Bit L) (α₂ := Fin N)]
  congr 1
  · simp only [rate,he]; rfl
  refine sum_congr rfl fun b _ => Fintype.sum_equiv p _ _ (fun i => relabel_rate _ _ _ _ i)

def amplitudes : {k : ℕ} → Named L N → Trail L N k → ℝ
  | 0,_,_ => 1
  | _+1,x,w => bose x (w 0).2 (w 0).1 * amplitudes (w 0).2 (Fin.tail w)

theorem telescopes (x : Named L N) {k : ℕ} (w : Trail L N k) :
    amplitudes x w = steps x w * root (finish x w) / root x := by
  induction k generalizing x with
  | zero =>
    rw [amplitudes,steps,finish,one_mul,div_self (root_pos _).ne']
  | succ k ih =>
    rw [amplitudes,steps,finish,bose,ih]
    have hx := root_pos x
    have hy := root_pos (w 0).2
    field_simp

theorem closed_bose (x : Named L N) (p : Perm N) {k : ℕ} (w : Trail L N k) :
    closed x p w = if finish x w = relabel x p then amplitudes x w else 0 := by
  rw [closed,telescopes]
  split
  · rename_i he
    rw [he,show root (relabel x p) = root x from rfl,mul_div_cancel_right₀ _ (root_pos _).ne']
  · rfl

end Cycles.Path
