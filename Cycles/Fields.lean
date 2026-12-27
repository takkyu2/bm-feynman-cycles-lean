module

public import Cycles.Cuts
public import Cycles.Time

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

open scoped Fin.CommRing
variable [NeZero n] {i j : Fin n}

theorem deriv_z (i : Fin n) : ringH n * zed i - zed i * ringH n = (2:ℝ) • skew i := by
  rw [ringH,ising,neg_mul,mul_neg,sub_neg_eq_add,neg_add_eq_sub,Finset.mul_sum,Finset.sum_mul,
    ← sum_sub_distrib,sum_eq_single i]
  · have h : ex i * zed i = -(zed i * ex i) := zm_anti _ _ (by simp)
    rw [mul_add,add_mul,← mul_assoc,h,mul_assoc (zed i) (zed (next _)),
      zz_comm (next i),← mul_assoc,skew,two_smul]
    abel
  · intro j _ hj
    have h : ex j * zed i = zed i * ex j := zm_comm _ _ (by simp [hj.symm])
    rw [mul_add,add_mul,← mul_assoc,zz_comm i,mul_assoc,zz_comm i (next j),
      ← mul_assoc,h,sub_self]
  simp

theorem Ground.velocity (hu : Ground n u) (i : Fin n) :
    RForm.shifted (ringH n) (base n) (zed i *ᵥ u) = (2:ℝ) • (skew i *ᵥ u) := by
  have h := congrArg (fun M => M *ᵥ u) (deriv_z i)
  simpa only [RForm.shifted,sub_mulVec,← mulVec_mulVec,hu.2.2.2.1,mulVec_smul,smul_mulVec] using h

omit [NeZero n] in
theorem fields_orthogonal (u : Vec (Fin n)) (h : j ≠ i) :
    (zed i *ᵥ u) ⬝ᵥ (skew j *ᵥ u) = 0 := by
  have hx : ex j * zed i = zed i * ex j := zm_comm _ _ (by simp [h.symm])
  have hh : zed i * skew j = skew j * zed i := by
    rw [skew,← mul_assoc,zz_comm,mul_assoc,← hx,← mul_assoc]
  have he := move (zed i) u (skew j *ᵥ u)
  rw [zed_t,mulVec_mulVec,hh,← mulVec_mulVec,move,skew_t,neg_mulVec,neg_dotProduct,
    dotProduct_comm (skew j *ᵥ u)] at he
  linarith only [he]

/-- The two-point function of a single finite ring in continuous imaginary time. -/
def correlation (u : Vec (Fin n)) (i j : Fin n) (t : ℝ) :=
  (zed i *ᵥ u) ⬝ᵥ propagate (ringH n) (base n) t *ᵥ (zed j *ᵥ u)

def G (u : Vec (Fin n)) (k : ℕ) (t : ℝ) := correlation u 0 (↑k : Fin n) t

theorem Ground.initial (hu : Ground n u) (hk : k < n) : G u k 0 = Spin.spatial n k := by
  rw [G,correlation,prop_zero,one_mulVec,hu.spatial hk]

theorem Ground.translated (hu : Ground n u) (i j l : Fin n) (t : ℝ) :
    correlation u (i+l) (j+l) t = correlation u i j t := by
  rw [correlation,correlation,← shift_dot l (zed i *ᵥ u),hu.shifted]
  conv_rhs => arg 2;rw [mulVec_mulVec,← prop_commute _ _ _ (shift_h l).symm,
    ← mulVec_mulVec,hu.shifted]

theorem sym_corr (u : Vec (Fin n)) (i j : Fin n) (t : ℝ) :
    correlation u i j t = correlation u j i t :=
  prop_swap (ising_sym _) _ _ _ _

theorem Ground.shift_velocity (hu : Ground n u) (l i : Fin n) :
    shift l *ᵥ (skew i *ᵥ u) = skew (i+l) *ᵥ u := by
  rw [skew,skew,mulVec_mulVec,← mul_assoc,shift_z,mul_assoc,shift_x,← mul_assoc,
    ← mulVec_mulVec,hu.fixed]

theorem Ground.force (hu : Ground n u) (hk : k < n) :
    (skew 0 *ᵥ u) ⬝ᵥ (skew (↑k:Fin n) *ᵥ u) = temporal n k := by
  rw [Fin.natCast_eq_mk hk];exact temporal_eq hu hk

end Cycles.Spin
