module

public import Cycles.Ising
public import Cycles.Sector

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α] {e : ℝ} {v : Vec α}

theorem links_change (p : α → α) (hp : Function.Injective p) (x : Space α) (b : α) :
    links p (turn b x) - links p x ≤ 4 := by
  let f (i : α) := if i = b then (2:ℝ) else 0
  have h (i : α) (_ : i ∈ univ) :
      sign (turn b x i) * sign (turn b x (p i)) - sign (x i) * sign (x (p i))
        ≤ f i + f (p i) := by
    have hl (y : Space α) : |sign (y i) * sign (y (p i))| ≤ 1 := by simp [abs_mul]
    have bound : sign (turn b x i) * sign (turn b x (p i)) - sign (x i) * sign (x (p i)) ≤ 2 :=
      by linarith [(abs_le.mp (hl (turn b x))).2,(abs_le.mp (hl x)).1]
    by_cases hi : i = b
    · have : 0 ≤ f (p i) := by unfold f;split <;> norm_num
      exact bound.trans (by rw [show f i = 2 by simp [f,hi]];linarith)
    by_cases hj : p i = b
    · simpa only [f,ite_eq_right hi,ite_eq_left hj,zero_add] using bound
    simp [f,turn,rev,hi,hj]
  rw [links,links,← sum_sub_distrib]
  refine (sum_le_sum h).trans ?_
  have he : ∑ i, f (p i) = ∑ i, f i :=
    (Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩).sum_comp f
  rw [sum_add_distrib,he]
  norm_num [f]

def ratio (v : Vec α) (x : Space α) (i : α) := v (turn i x) / v x

theorem ratio_sum {p : α → α} (h : ∀ x, 0 < v x) (he : ising p *ᵥ v = e • v)
    (x : Space α) : ∑ i, ratio v x i = -e - links p x := by
  have hx := congrFun he x
  rw [ising_vec,Pi.smul_apply,smul_eq_mul] at hx
  simp only [ratio,← sum_div]
  apply (div_eq_iff (h x).ne').mpr
  linarith

theorem one_ratio {p : α → α} (hp : Function.Injective p) (h : ∀ x, 0 < v x)
    (he : ising p *ᵥ v = e • v) (b : α) (z : Space α) :
    ratio v z b ≤ 2 + Real.sqrt 5 := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => ratio v x b) univ_nonempty
  refine (hx z (mem_univ _)).trans ?_
  have hsum : (∑ i, (ratio v x i - ratio v (turn b x) i)) ≤ 4 := by
    rw [sum_sub_distrib,ratio_sum h he,ratio_sum h he]
    linarith only [links_change p hp x b]
  have hd (i : α) : 0 ≤ ratio v x i - ratio v (turn b x) i := by
    have hy := hx (turn i x) (mem_univ _)
    unfold ratio at hy ⊢
    rw [turn_comm i b]
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ (h _) (h _)]
    rw [div_le_div_iff₀ (h _) (h _)] at hy
    linarith only [hy]
  have ht := (single_le_sum (f:=fun i => ratio v x i - ratio v (turn b x) i)
    (fun i _ => hd i) (mem_univ b)).trans hsum
  rw [show ratio v (turn b x) b = (ratio v x b)⁻¹ by simp [ratio]] at ht
  have ha : 0 < ratio v x b := div_pos (h _) (h _)
  have hc := mul_le_mul_of_nonneg_right ht ha.le
  rw [sub_mul, inv_mul_cancel₀ ha.ne'] at hc
  nlinarith only [hc,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]

theorem ratio_bounds {p : α → α} (hp : Function.Injective p) (h : ∀ x, 0 < v x)
    (he : ising p *ᵥ v = e • v) (b : α) (x : Space α) :
    1 / 5 ≤ ratio v x b ∧ ratio v x b ≤ 5 := by
  have hh (x : Space α) : ratio v x b ≤ 5 :=
    (one_ratio hp h he b x).trans (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)])
  refine ⟨?_,hh x⟩
  have h' := hh (turn b x)
  rw [ratio,turn_turn,div_le_iff₀ (h _)] at h'
  rw [ratio,le_div_iff₀ (h _)]
  linarith

theorem along_bij (L : ℕ) : Function.Bijective (@along L) := by
  suffices h : Function.Injective (@along L) from ⟨h,Finite.surjective_of_injective h⟩
  rintro ⟨⟨x,a⟩,i⟩ ⟨⟨y,b⟩,j⟩ hh
  simp only [along,tip,Prod.mk.injEq] at hh
  obtain ⟨⟨hx,rfl⟩,rfl⟩ := hh
  rw [add_right_cancel hx]

theorem spin_eq (L : ℕ) : spinK L = ising along := by
  apply mulVec_injective
  funext v x
  rw [ising_vec,mulVec,dotProduct]
  simp only [spinK,Matrix.of_apply,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,
    mem_univ,ite_true,sum_mul,one_mul]
  rw [sum_comm]
  simp only [neg_mul,neg_add,← sub_eq_add_neg,links,zz,sign]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (flip x i)]
  · simp [flip,turn_eq]
  · intro y _ hy; rw [ite_eq_right hy.symm]
  · simp

end Cycles.Spin
