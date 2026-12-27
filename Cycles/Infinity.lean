module

public import Cycles.KernelBounds
public import Cycles.Absolute

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

def vacuum (L : ℕ) : Vec (Fin (L+5)) := (physical_ground _).choose
theorem ground (L : ℕ) : Ground (L+5) (vacuum L) := (physical_ground _).choose_spec

def modes (L : ℕ) := (RForm.split (ground L).gap.1).choose
def values (L : ℕ) := (RForm.split (ground L).gap.1).choose_spec.choose

theorem frame (L : ℕ) : Frame (ringH (L+5)) (modes L) (values L) :=
  (RForm.split (ground L).gap.1).choose_spec.choose_spec

def HasLimit (f : ℕ → ℝ) := ∃ a, Tendsto f atTop (𝓝 a)

namespace HasLimit
variable {f g : ℕ → ℝ}
theorem const (a : ℝ) : HasLimit (fun _ => a) := ⟨a,tendsto_const_nhds⟩
theorem transfer (hf : HasLimit f) (h : ∀ᶠ L in atTop, f L = g L) : HasLimit g :=
  ⟨hf.choose,hf.choose_spec.congr' h⟩
theorem cong (hf : HasLimit f) (h : ∀ L, f L = g L) : HasLimit g :=
  hf.transfer (Eventually.of_forall h)
theorem neg (hf : HasLimit f) : HasLimit (fun L => -f L) := ⟨_,hf.choose_spec.neg⟩
theorem mul (hf : HasLimit f) (hg : HasLimit g) : HasLimit (fun L => f L * g L) :=
  ⟨_,hf.choose_spec.mul hg.choose_spec⟩
theorem add (hf : HasLimit f) (hg : HasLimit g) : HasLimit (fun L => f L + g L) :=
  ⟨_,hf.choose_spec.add hg.choose_spec⟩
theorem sub (hf : HasLimit f) (hg : HasLimit g) : HasLimit (fun L => f L - g L) :=
  ⟨_,hf.choose_spec.sub hg.choose_spec⟩
theorem finite {X : Type} {s : Finset X} {F : ℕ → X → ℝ}
    (h : ∀ i ∈ s, HasLimit (fun L => F L i)) :
    HasLimit (fun L => ∑ i ∈ s, F L i) := by
  choose! p hp using (show ∀ i ∈ s, ∃ a, Tendsto (fun L => F L i) atTop (𝓝 a) from h)
  exact ⟨_,tendsto_finsetSum s hp⟩

end HasLimit

theorem anti_limit (i j : ℕ) :
    HasLimit (fun L => anti (L+5) (↑i) (↑j)) := by
  let a : ℝ := ((i:ℝ) - j + 1/2)*π
  have ha : a ≠ 0 := by
    have hz : (i:ℝ) - j + 1/2 ≠ 0 := by
      intro h
      have he : 2*i+1 = 2*j := by exact_mod_cast (show 2*(i:ℝ)+1 = 2*(j:ℝ) by linarith)
      omega
    exact mul_ne_zero hz Real.pi_ne_zero
  have hs := (continuous_sinc.tendsto 0).comp (period_top.const_div_atTop a)
  rw [sinc_zero] at hs
  have hc : HasLimit (fun L => 1/a / sinc (a/(period L:ℝ))) :=
    ⟨_,(tendsto_const_nhds (x:=1/a)).div hs one_ne_zero⟩
  refine hc.transfer ?_
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with L hi hj
  have hp : 0 < (period L:ℝ) := Nat.cast_pos.mpr (period_pos _)
  have he : theta (L+5) ((i:ℝ)-j) = a / (period L:ℝ) := by unfold theta mesh a period;ring
  rw [anti,of_apply,Fin.natCast_eq_mk (by omega : i < L+5),Fin.natCast_eq_mk (by omega : j < L+5)]
  change 1/a / sinc (a/↑(period L)) = cosec (L+5) ((i:ℝ)-j) / (period L:ℝ)
  rw [cosec,he,sinc_of_ne_zero (div_ne_zero ha hp.ne')]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  field_simp

end Cycles.Optic
