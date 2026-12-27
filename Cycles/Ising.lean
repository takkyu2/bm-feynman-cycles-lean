module

public import Cycles.Pauli
public import Cycles.Perron

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α] {e : ℝ}

def links (p : α → α) (x : Space α) : ℝ := ∑ i, sign (x i) * sign (x (p i))
def ising (p : α → α) : Mat α := -∑ i, (zed i * zed (p i) + ex i)

theorem ising_sym (p : α → α) : (ising p)ᵀ = ising p := by
  simp only [ising,transpose_neg,transpose_sum,transpose_add,transpose_mul,zed_t,ex_t]
  exact congrArg Neg.neg (sum_congr rfl fun i _ => by rw [zz_comm])

theorem ising_vec (p : α → α) (v : Vec α) (x : Space α) :
    (ising p *ᵥ v) x = -(links p x * v x + ∑ i, v (turn i x)) := by
  simp only [ising,links,neg_mulVec,sum_mulVec,Pi.neg_apply,Finset.sum_apply,add_mulVec,
    Pi.add_apply,← mulVec_mulVec,zed_vec,ex_vec,sum_add_distrib,sum_mul,mul_assoc]

theorem parity_comm (p : α → α) : parity α * ising p = ising p * parity α := by
  apply mulVec_injective;funext v x
  have he : links p (rev univ x) = links p x := by simp [links,rev]
  simp only [← mulVec_mulVec,parity,mask_vec,ising_vec,he]
  simp only [turn,rev_comm (univ : Finset α)]

theorem connected (p : α → α) : Perron.Connects (fun v => ising p *ᵥ v) := by
  intro d v hn he x hx
  have step (y : Space α) (hy : v y = 0) (i : α) : v (turn i y) = 0 := by
    have hz := congrFun he y
    change (ising p *ᵥ v) y = d * v y at hz
    simp only [ising_vec,hy,mul_zero,zero_add,neg_eq_zero] at hz
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => hn (turn j y))).mp hz i (mem_univ _)
  have hs (S : Finset α) : v (rev S x) = 0 := by
    induction S using Finset.induction_on with
    | empty => rwa [rev_empty]
    | @insert i S hi ih =>
      rw [rev_insert _ hi,turn,rev_comm]
      exact step _ ih i
  funext y
  let S := univ.filter fun i => x i ≠ y i
  have h : rev S x = y := by
    funext i;simp only [rev,S,mem_filter,mem_univ,true_and]
    cases x i <;> cases y i <;> decide
  rw [← h]
  exact hs S

theorem positive_ground (p : α → α) :
    ∃ (e : ℝ) (v : Vec α), (∀ x, 0 < v x) ∧ ising p *ᵥ v = e • v ∧
      parity α *ᵥ v = v ∧ v ⬝ᵥ v = 1 ∧
      ∀ (a : ℝ) (u : Vec α), u ≠ 0 → ising p *ᵥ u = a • u →
        e ≤ a ∧ (a = e → ∃ c : ℝ, u = c • v) := by
  have hs : Perron.Symmetric (fun v => ising p *ᵥ v) := by
    intro u v
    rw [dotProduct_mulVec,← mulVec_transpose,ising_sym]
  have hz : Perron.AtZero (fun v => ising p *ᵥ v) := by
    intro v hn i hi
    change (ising p *ᵥ v) i ≤ 0
    rw [ising_vec,hi,mul_zero,zero_add]
    exact neg_nonpos.mpr (sum_nonneg fun _ _ => hn _)
  obtain ⟨d,u,hp,he,hbest⟩ := Perron.pf hs hz (connected p)
  have hu : u ⬝ᵥ u > 0 := sum_pos (fun i _ => mul_pos (hp i) (hp i)) univ_nonempty
  let c := (Real.sqrt (u ⬝ᵥ u))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos_of_pos hu)
  have hper : parity α *ᵥ u = u := by
    have hv : parity α *ᵥ u ≠ 0 := by
      intro h
      have h₀ := congrFun h (fun _ => true)
      rw [parity,mask_vec] at h₀
      exact (hp _).ne' h₀
    have hd : ising p *ᵥ (parity α *ᵥ u) = d • (parity α *ᵥ u) := by
      rw [mulVec_mulVec,← parity_comm,← mulVec_mulVec,he,mulVec_smul]
    obtain ⟨b,hb⟩ := (hbest _ _ hv hd).2 rfl
    let x : Space α := fun _ => true
    have hh (x : Space α) : u (rev univ x) = b * u x := by
      simpa only [parity,mask_vec,Pi.smul_apply,smul_eq_mul] using congrFun hb x
    have hb' : 0 < b := pos_of_mul_pos_left ((hh x) ▸ hp _) (hp _).le
    have h₁ := hh (rev univ x)
    rw [rev_rev,hh,← mul_assoc] at h₁
    have h₂ : b * b = 1 := mul_right_cancel₀ (hp x).ne' (h₁.symm.trans (one_mul _).symm)
    have hb1 : b = 1 := by nlinarith
    rw [hb,hb1,one_smul]
  refine ⟨d,c • u,fun x => mul_pos hc (hp x),?_,?_,?_,?_⟩
  · rw [mulVec_smul,he,smul_comm]
  · rw [mulVec_smul,hper]
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
      show c * c = (u ⬝ᵥ u)⁻¹ by unfold c; rw [← mul_inv,Real.mul_self_sqrt hu.le],
      inv_mul_cancel₀ hu.ne']
  · intro a w hw haw
    refine ⟨(hbest _ _ hw haw).1,fun ha => ?_⟩
    obtain ⟨b,rfl⟩ := (hbest _ _ hw haw).2 ha
    exact ⟨b/c,by rw [smul_smul,div_mul_cancel₀ _ hc.ne']⟩

end Cycles.Spin
