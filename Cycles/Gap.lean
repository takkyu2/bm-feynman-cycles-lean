module

public import Cycles.Modes
public import Cycles.RankOne

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
variable {X : Type} [Fintype X] [DecidableEq X] {H U : Matrix X X ℝ} {d u : X → ℝ}
  {e g t : ℝ}

def Gap (H : Matrix X X ℝ) (e : ℝ) (u : X → ℝ) (g : ℝ) :=
  Hᵀ = H ∧ u ⬝ᵥ u = 1 ∧ H *ᵥ u = e • u ∧ 0 < g ∧ ∀ v : X → ℝ,
    g * (v ⬝ᵥ v - (u ⬝ᵥ v)^2) ≤ v ⬝ᵥ H *ᵥ v - e * (v ⬝ᵥ v)

def traceZ (H : Matrix X X ℝ) (e t : ℝ) := Real.exp (t*e) * (heat t H).trace

theorem Frame.boltzmann (h : Frame H U d) (e t : ℝ) :
    traceZ H e t = ∑ i, Real.exp (-t*(d i-e)) := by
  rw [traceZ,h.trace,mul_sum]
  exact sum_congr rfl fun i _ => by rw [← Real.exp_add]; congr 1; ring

theorem Frame.energy (h : Frame H U d) (i : X) : U.col i ⬝ᵥ H *ᵥ U.col i = d i := by
  rw [h.eigen,dotProduct_smul,h.unit,smul_eq_mul,mul_one]

theorem Frame.ortho (h : Frame H U d) (hs : Hᵀ = H) (he : H *ᵥ u = e • u)
    {i : X} (hi : d i ≠ e) : u ⬝ᵥ U.col i = 0 := by
  have hv := move H u (U.col i)
  rw [hs,he,h.eigen,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hv
  exact (mul_eq_zero.mp (by rw [sub_mul,sub_eq_zero.mpr hv] : (d i-e)*(u ⬝ᵥ U.col i) = 0)).resolve_left
    (sub_ne_zero.mpr hi)

theorem Frame.norm_sum (h : Frame H U d) (u : X → ℝ) : ∑ i, (u ⬝ᵥ U.col i)^2 = u ⬝ᵥ u := by
  simp only [dotProduct_comm u (U.col _)]
  exact h.parseval u

theorem traceZ_lower (hs : Hᵀ = H) (hn : u ⬝ᵥ u = 1) (he : H *ᵥ u = e • u) (t : ℝ) :
    1 ≤ traceZ H e t := by
  obtain ⟨U,d,h⟩ := RForm.split hs
  rw [h.boltzmann,← hn,← h.norm_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hd : d i = e
  · have hh := residual hn (U.col i)
    rw [hd,sub_self,mul_zero,Real.exp_zero]
    rwa [h.unit,sub_nonneg] at hh
  rw [h.ortho hs he hd,zero_pow (by norm_num : 2 ≠ 0)]
  exact (Real.exp_pos _).le

theorem Gap.band (hg : Gap H e u g) (hf : Frame H U d) (i : X) :
    (d i = e ∧ (u ⬝ᵥ U.col i)^2 = 1) ∨ (e+g ≤ d i ∧ u ⬝ᵥ U.col i = 0) := by
  obtain ⟨hs,hn,he,hg,hq⟩ := hg
  have h := hq (U.col i)
  rw [hf.energy,hf.unit,mul_one] at h
  by_cases hd : d i = e
  · have hh := residual hn (U.col i)
    rw [hf.unit] at hh
    exact Or.inl ⟨hd,by nlinarith⟩
  have hv := hf.ortho hs he hd
  rw [hv] at h
  exact Or.inr ⟨by linarith,hv⟩

theorem Gap.trace_ub (hg : Gap H e u g) (ht : 0 ≤ t) :
    traceZ H e t ≤ 1 + Fintype.card X * Real.exp (-t*g) := by
  obtain ⟨U,d,h⟩ := RForm.split hg.1
  have hb (i : X) (_ : i ∈ univ) :
      Real.exp (-t*(d i-e)) ≤ (u ⬝ᵥ U.col i)^2 + Real.exp (-t*g) := by
    rcases hg.band h i with ⟨he,hi⟩|⟨he,hi⟩
    · rw [he,sub_self,mul_zero,Real.exp_zero,hi]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [hi,zero_pow (by norm_num : 2 ≠ 0),zero_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr ht))
  rw [h.boltzmann]
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_add_distrib,h.norm_sum,hg.2.1,sum_const,card_univ,nsmul_eq_mul]

end Cycles.RForm
