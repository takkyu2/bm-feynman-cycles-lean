module

public import Cycles.Clifford
public import Cycles.RealForm

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix RForm
variable {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}

def conditions (U : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (P : Mat (Fin n)) :=
  Projector P ∧ P.trace * 2^S.card = 2^n ∧
  (∀ i, modeSign U i * P = P * modeSign U i) ∧
  (∀ i ∈ S, modeSign U i * P = -P) ∧
  (∀ i ∉ S, P * majB i = majB i * P) ∧
  ∀ v : Vec (Fin n), 2 * (v ⬝ᵥ v - v ⬝ᵥ P *ᵥ v) ≤
    ∑ i ∈ S, (v ⬝ᵥ v + v ⬝ᵥ modeSign U i *ᵥ v)

theorem half_comm {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℝ}
    (h : A * B = B * A) :
    ((1/2:ℝ) • (1-A)) * B = B * ((1/2:ℝ) • (1-A)) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,h,one_mul,mul_one]

theorem project_joint (hu : U * Uᵀ = 1) (S : Finset (Fin n)) :
    ∃ P, conditions U S P := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,⟨transpose_one,one_mul _⟩,?_,fun i => by simp,by simp,by simp,?_⟩
    · rw [trace_one]
      simp [Space]
    intro v; simp
  | @insert i S hi ih =>
    obtain ⟨P,hp,ht,hc,hs,hb,hq⟩ := ih
    let T := (1/2:ℝ) • (1 - modeSign U i)
    have hpc : T * P = P * T := half_comm (hc i)
    have ht' : Projector T := proj_half (mode_t _ _) (mode_sq hu _)
    refine ⟨T*P,ht'.mul hp hpc,?_,?_,?_,?_,?_⟩
    · have h0 : (modeSign U i * P).trace = 0 := by
        apply trace_flip (majB_sq i)
        rw [mul_assoc,hb i hi,← mul_assoc,mode_same,neg_mul,mul_assoc]
      rw [card_insert_of_notMem hi,pow_succ,← ht]
      unfold T
      rw [Matrix.smul_mul,sub_mul,one_mul,trace_smul,trace_sub,h0,smul_eq_mul];ring
    · intro j
      have hm : T * modeSign U j = modeSign U j * T := half_comm (mode_comm hu _ _)
      rw [← mul_assoc,← hm,mul_assoc,hc,mul_assoc]
    · intro j hj
      rcases mem_insert.mp hj with he|hj
      · subst j
        have hm : modeSign U i * T = -T := by
          unfold T
          rw [Matrix.mul_smul,mul_sub,mul_one,mode_sq hu,← neg_sub 1,smul_neg]
        rw [← mul_assoc,hm,neg_mul]
      have hm : T * modeSign U j = modeSign U j * T := half_comm (mode_comm hu _ _)
      rw [← mul_assoc,← hm,mul_assoc,hs j hj,mul_neg]
    · intro j hj
      have hji : i ≠ j := fun e => hj (mem_insert.mpr (Or.inl e.symm))
      have hj' : j ∉ S := fun h => hj (mem_insert_of_mem h)
      have hm : T * majB j = majB j * T := half_comm (mode_other U hji)
      rw [mul_assoc,hb j hj',← mul_assoc,hm,mul_assoc]
    intro v
    rw [sum_insert hi]
    have hv : 2*(v ⬝ᵥ v - v ⬝ᵥ T *ᵥ v) = v ⬝ᵥ v + v ⬝ᵥ modeSign U i *ᵥ v :=
      proj_half_id _ _
    linarith only [hv,hq v,ht'.intersection hp hpc v]

theorem project_vacuum (hu : U * Uᵀ = 1) :
    ∃ P : Mat (Fin n), Projector P ∧ P.trace = 1 ∧ (∀ i, modeSign U i * P = -P) ∧
      ∀ v : Vec (Fin n), 2 * (v ⬝ᵥ v - v ⬝ᵥ P *ᵥ v) ≤
        ∑ i, (v ⬝ᵥ v + v ⬝ᵥ modeSign U i *ᵥ v) := by
  obtain ⟨P,hp,ht,_,hs,_,hq⟩ := project_joint hu univ
  simp only [card_univ,Fintype.card_fin] at ht
  exact ⟨P,hp,mul_right_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)
    (ht.trans (one_mul _).symm),fun i => hs i (mem_univ _),hq⟩

theorem annihilation {P : Mat (Fin n)} (hs : ∀ i, modeSign U i * P = -P) (i : Fin n) :
    rotated U i * P = majB i * P := by
  have he := congrArg (majB i * ·) (hs i)
  simp only [modeSign,← mul_assoc,majB_sq,neg_mul,one_mul,mul_neg,neg_inj] at he
  exact he

end Cycles.Spin
