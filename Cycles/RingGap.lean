module

public import Cycles.Dual
public import Cycles.RankOne

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix RForm Polar
variable {n : ℕ} [NeZero n]

theorem even_free (v : Vec (Fin n)) (hv : parity (Fin n) *ᵥ v = v) :
    free n (-1) *ᵥ v = ringH n *ᵥ v :=
  free_on (by norm_num) v (by simp [hv])

theorem odd_free (v : Vec (Fin n)) (hv : parity (Fin n) *ᵥ v = -v) :
    free n 1 *ᵥ v = ringH n *ᵥ v :=
  free_on (by norm_num) v (by simp [hv])

theorem paired (v : Vec (Fin n)) :
    (parity (Fin n) *ᵥ v) ⬝ᵥ ringH n *ᵥ (parity (Fin n) *ᵥ v) =
      v ⬝ᵥ ringH n *ᵥ v ∧
    (parity (Fin n) *ᵥ v) ⬝ᵥ (parity (Fin n) *ᵥ v) = v ⬝ᵥ v := by
  have hs : parity (Fin n) * parity (Fin n) = 1 := mask_sq _
  have he (u : Vec (Fin n)) :
      (parity (Fin n) *ᵥ v) ⬝ᵥ (parity (Fin n) *ᵥ u) = v ⬝ᵥ u := by
    have hh := move (parity (Fin n)) v (parity (Fin n) *ᵥ u)
    rw [show (parity (Fin n))ᵀ = parity (Fin n) from mask_t _,mulVec_mulVec,hs,one_mulVec] at hh
    exact hh.symm
  exact ⟨by rw [ringH,mulVec_mulVec,← parity_comm,← mulVec_mulVec,he],he v⟩

def Ground (n : ℕ) [NeZero n] (u : Vec (Fin n)) :=
  (∀ x, 0 < u x) ∧ u ⬝ᵥ u = 1 ∧ parity (Fin n) *ᵥ u = u ∧ ringH n *ᵥ u = base n • u ∧
  (∀ i, rotated (anti n) i *ᵥ u = majB i *ᵥ u) ∧
  (∀ v, (1/(n:ℝ)) * (v ⬝ᵥ v - (u ⬝ᵥ v)^2) ≤
    v ⬝ᵥ ringH n *ᵥ v - base n * (v ⬝ᵥ v))

theorem gap_parities {u : Vec (Fin n)} (hu : u ⬝ᵥ u = 1)
    (hp : parity (Fin n) *ᵥ u = u)
    (he : ∀ v, 4/(n:ℝ) * (v ⬝ᵥ v - (u ⬝ᵥ v)^2) ≤
      v ⬝ᵥ free n (-1) *ᵥ v - base n * (v ⬝ᵥ v)) (v : Vec (Fin n)) :
    (1/(n:ℝ)) * (v ⬝ᵥ v - (u ⬝ᵥ v)^2) ≤ v ⬝ᵥ ringH n *ᵥ v - base n * (v ⬝ᵥ v) := by
  let T := parity (Fin n)
  have hh : T *ᵥ (T *ᵥ v) = v := by rw [mulVec_mulVec,show T*T = 1 from mask_sq _,one_mulVec]
  have hc : u ⬝ᵥ (T *ᵥ v) = u ⬝ᵥ v := by rw [move,show Tᵀ = T from mask_t _,hp]
  have h₁ : (1/(n:ℝ)) * ((v + T *ᵥ v) ⬝ᵥ (v + T *ᵥ v) - (u ⬝ᵥ (v + T *ᵥ v))^2) ≤
      (v + T *ᵥ v) ⬝ᵥ ringH n *ᵥ (v + T *ᵥ v) - base n * ((v + T *ᵥ v) ⬝ᵥ (v + T *ᵥ v)) := by
    have ht : T *ᵥ (v + T *ᵥ v) = v + T *ᵥ v := by rw [mulVec_add,hh,add_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by norm_num : (1:ℝ) ≤ 4) (count_pos n).le) (residual hu _)) ?_
    rw [← even_free _ ht]
    exact he _
  have h₂ := vacuum_periodic (v - T *ᵥ v)
  have ht : T *ᵥ (v - T *ᵥ v) = -(v - T *ᵥ v) := by rw [mulVec_sub,hh,neg_sub]
  rw [odd_free _ ht] at h₂
  simp only [mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    hc] at h₁ h₂
  have hx := (paired v).1
  have hy := (paired v).2
  change (T *ᵥ v) ⬝ᵥ ringH n *ᵥ (T *ᵥ v) = _ at hx
  change (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = _ at hy
  rw [hx,hy] at h₁ h₂
  linarith only [h₁,h₂]

theorem physical_ground (n : ℕ) [NeZero n] : ∃ u, Ground n u := by
  obtain ⟨e,u,hp,he,hr,hu,hm⟩ := positive_ground (@Spin.next n _)
  have hb := base_upper (n:=n) (e:=e) (rayleigh (ising_sym _) fun a x h h' => (hm a x h h').1)
  obtain ⟨P,hP,hT,hs,_,hg⟩ := vacuum_anti n
  have hf := hg u
  rw [even_free _ hr,ringH,he,dotProduct_smul,smul_eq_mul,hu,mul_one,mul_one] at hf
  have hg' : 0 < (4:ℝ)/n := div_pos (by norm_num) (count_pos n)
  have hn := hP.comp.nonneg u
  rw [sub_mulVec,one_mulVec,dotProduct_sub,hu] at hn
  have hd : base n = e := le_antisymm
    (by linarith only [hf,mul_nonneg hg'.le hn]) hb
  have hm' : 1 ≤ u ⬝ᵥ P *ᵥ u := by
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonpos_right (hf.trans (sub_nonpos.mpr hb)) hg'
  have hpu : P = vecMulVec u u := rank_one hP hT hu hm'
  have hx : P *ᵥ u = u := by rw [hpu,outer,hu,one_smul]
  refine ⟨u,hp,hu,hr,hd.symm ▸ he,fun i => ?_,gap_parities hu hr ?_⟩
  · have hv := congrArg (fun M => M *ᵥ u) (annihilation hs i)
    simpa only [← mulVec_mulVec,hx] using hv
  intro v
  simpa only [hpu,outer_form] using hg v

end Cycles.Spin
