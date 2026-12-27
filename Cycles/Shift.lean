module

public import Cycles.Temporal
public import Cycles.Band

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

variable [NeZero n]

def shift (i : Fin n) : Mat (Fin n) :=
  Matrix.of fun x y => if (fun j => x (j+i)) = y then 1 else 0

omit [NeZero n] in
theorem shift_vec (i : Fin n) (v : Vec (Fin n)) (x : Space (Fin n)) :
    (shift i *ᵥ v) x = v (fun j => x (j+i)) := by simp [shift,mulVec,dotProduct,ite_mul]

theorem shift_add (i j : Fin n) : shift (i+j) = shift i * shift j := by
  apply mulVec_injective;funext v x
  simp only [← mulVec_mulVec,shift_vec]
  congr 1;funext s;rw [add_assoc,add_comm j]

theorem shift_zero : shift (0 : Fin n) = 1 := by
  apply mulVec_injective;funext v x;simp [shift_vec]

theorem shift_t (i : Fin n) : (shift i)ᵀ = shift (-i) := by
  ext x y
  have h : (fun j => y (j+i)) = x ↔ (fun j => x (j+-i)) = y := by
    constructor <;> intro h
    · subst x;funext j;simp
    subst y;funext j;simp
  simp only [transpose_apply,shift,of_apply,h]

theorem shift_dot (i : Fin n) (v u : Vec (Fin n)) :
    (shift i *ᵥ v) ⬝ᵥ (shift i *ᵥ u) = v ⬝ᵥ u := by
  rw [move,shift_t,mulVec_mulVec,← shift_add,neg_add_cancel,shift_zero,one_mulVec]

omit [NeZero n] in
theorem shift_z (i j : Fin n) : shift i * zed j = zed (j+i) * shift i := by
  apply mulVec_injective;funext v x;simp only [← mulVec_mulVec,shift_vec,zed_vec]

omit [NeZero n] in
theorem shift_x (i j : Fin n) : shift i * ex j = ex (j+i) * shift i := by
  apply mulVec_injective;funext v x;simp only [← mulVec_mulVec,shift_vec,ex_vec]
  congr 1;funext k;simp [turn,rev]

theorem shift_h (i : Fin n) : shift i * ringH n = ringH n * shift i := by
  rw [ringH,ising,mul_neg,neg_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  refine sum_equiv (Equiv.addRight i) (by simp) fun j _ => ?_
  rw [Equiv.coe_addRight,mul_add,add_mul,shift_x,← mul_assoc,shift_z,mul_assoc,shift_z,
    ← mul_assoc]
  simp only [next,add_right_comm j 1]

theorem Ground.fixed (hu : Ground n u) (i : Fin n) : shift i *ᵥ u = u := by
  let v := shift i *ᵥ u
  have hv : v ⬝ᵥ v = 1 := (shift_dot i u u).trans hu.2.1
  have hh : ringH n *ᵥ v = base n • v := by
    unfold v;rw [mulVec_mulVec,← shift_h,← mulVec_mulVec,hu.2.2.2.1,mulVec_smul]
  have h := hu.2.2.2.2.2 v
  rw [hh,dotProduct_smul,smul_eq_mul,sub_self,hv] at h
  have h₀ : 0 < (1:ℝ)/n := div_pos one_pos (count_pos n)
  have ht : (u ⬝ᵥ v)^2 = 1 := by
    have hy := residual hu.2.1 v
    rw [hv] at hy
    exact le_antisymm (by linarith only [hy]) (by nlinarith only [h,h₀])
  have hp : 0 < u ⬝ᵥ v := sum_pos (fun x _ => mul_pos (hu.1 x) (by
    unfold v;rw [shift_vec];exact hu.1 _)) univ_nonempty
  have he : u ⬝ᵥ v = 1 := by nlinarith
  exact (overlap_one hu.2.1 hv ht).trans (by rw [he,one_smul])

theorem Ground.shifted (hu : Ground n u) (i j : Fin n) :
    shift i *ᵥ (zed j *ᵥ u) = zed (j+i) *ᵥ u := by
  rw [mulVec_mulVec,shift_z,← mulVec_mulVec,hu.fixed]

open scoped Fin.CommRing

theorem Ground.spatial (hu : Ground n u) (hk : k < n) :
    (zed 0 *ᵥ u) ⬝ᵥ (zed (↑k:Fin n) *ᵥ u) = Spin.spatial n k := by
  rw [Fin.natCast_eq_mk hk];exact spatial_eq hu hk

theorem Ground.reflect (hu : Ground n u) (i : Fin n) :
    (zed 0 *ᵥ u) ⬝ᵥ (zed (-i) *ᵥ u) = (zed 0 *ᵥ u) ⬝ᵥ (zed i *ᵥ u) := by
  rw [← shift_dot i,hu.shifted,hu.shifted,neg_add_cancel,zero_add,dotProduct_comm]

theorem spatial_reflect (hk : 0 < k) (hn : k < n) :
    spatial n k = spatial n (n-k) := by
  obtain ⟨u,hu⟩ := physical_ground n
  have he : (↑(n-k:ℕ):Fin n) = -(↑k:Fin n) := by
    rw [Nat.cast_sub hn.le,show (↑n:Fin n) = 0 by ext;simp,zero_sub]
  rw [← hu.spatial hn,← hu.spatial (by omega : n-k<n),he,hu.reflect]

end Cycles.Spin
