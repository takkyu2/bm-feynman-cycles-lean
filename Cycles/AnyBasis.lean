module

public import Cycles.Injectivity

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.RForm

open Matrix
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
variable {H U A : Matrix X X ℝ} {d u v : X → ℝ} {t s e g : ℝ}

theorem Frame.spectral (hf : Frame H U d) (v : X → ℝ) (e t : ℝ) :
    ∑ i, (v ⬝ᵥ U.col i)^2 * Real.exp (-t * (d i-e)) = v ⬝ᵥ propagate H e t *ᵥ v := by
  rw [hf.corr]
  exact sum_congr rfl fun i _ => by rw [sq,mul_comm]

theorem Frame.alternate {V : Matrix X X ℝ} {b : X → ℝ}
    (hf : Frame H U d) (hg : Frame H V b) (v : X → ℝ) (f : ℝ → ℝ) :
    ∑ i, (v ⬝ᵥ U.col i)^2 * f (d i) = ∑ j, (v ⬝ᵥ V.col j)^2 * f (b j) := by
  refine finite_laplace d (fun i => (v ⬝ᵥ U.col i)^2) b (fun j => (v ⬝ᵥ V.col j)^2)
    (fun t _ => ?_) f
  simpa only [sub_zero] using (hf.spectral v 0 t).trans (hg.spectral v 0 t).symm

end Cycles.RForm

namespace Cycles.Probe

open Matrix RForm
variable {L : ℕ} {p q : Basis L} {r : ℝ}

theorem swap_axes (p : Basis L) (t r : ℝ) (a : Bool) (f : ℝ → ℝ) :
    value p t r a f =
      2/(volume L:ℝ) * ∑ j, ∑ i, ((dipole L a *ᵥ p.1.col j) ⬝ᵥ p.1.col i)^2 *
        (gibbs L t r (p.2 i) * f (p.2 j-p.2 i)) := by
  rw [value];congr 1
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm,mul_left_comm];rfl

theorem value_independent (hp : Valid r p) (hq : Valid r q)
    (t : ℝ) (a : Bool) (f : ℝ → ℝ) : value p t r a f = value q t r a f := by
  rw [swap_axes,value];congr 1
  have he (j : State L) := hp.frame.alternate hq.frame (dipole L a *ᵥ p.1.col j)
    (fun x => gibbs L t r x * f (p.2 j - x))
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  have hx := hp.frame.alternate hq.frame (dipole L a *ᵥ q.1.col i)
    (fun x => gibbs L t r (q.2 i) * f (x-q.2 i))
  refine Eq.trans ?_ (hx.trans ?_)
  · refine sum_congr rfl fun j _ => ?_
    rw [dotProduct_comm (dipole L a *ᵥ p.1.col j),move,dipole_t]
  refine sum_congr rfl fun j _ => ?_
  have h : (dipole L a *ᵥ q.1.col i) ⬝ᵥ q.1.col j = Pentry q a i j := by
    rw [dotProduct_comm];exact dipole_pair q a j i
  rw [h,mul_left_comm]

theorem independent (hp : Valid r p) (t : ℝ) (a : Bool) {ν : ℝ} (hν : 0 < ν) :
    kubo p t r a ν = finite L t r a ν := by
  rw [finite,kubo_eq hp _ _ hν,kubo_eq (valid _ _) _ _ hν]
  exact value_independent hp (valid _ _) _ _ _

end Cycles.Probe
