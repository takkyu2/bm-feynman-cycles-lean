module

public import Cycles.Jet
public import Cycles.Integrate

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Optic

open Matrix Spin RForm Polar Real
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] {u d : Vec (Fin n)} {U : Mat (Fin n)}
variable {i j : Fin n} {t s : ℝ}

variable {L : ℕ}

def Ready (t : ℝ) := ∀ k : ℕ, HasLimit (fun L => jet k L t)

def bound (k : ℕ) := 2 * (65536 * 256^k * (k.factorial:ℝ))

theorem error_order (ht : Ready t) {ε : ℝ} (hε : 0 < ε) (k r : ℕ) :
    ∃ N, ∀ L ≥ N, ∀ M ≥ N, ∀ s : ℝ, 0 ≤ s → s ≤ 1/2 →
      |jet k L (t+s) - jet k M (t+s)| ≤ ε + mon (bound (k+r)) r s := by
  induction r generalizing k with
  | zero =>
    obtain ⟨N,h⟩ := eventually_atTop.1 (jet_uniform k)
    refine ⟨N, fun L hL M hM s _ _ => ?_⟩
    simp only [add_zero,mon,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,bound]
    exact (abs_sub _ _).trans (by linarith only [h L hL (t+s),h M hM (t+s),hε])
  | succ r ih =>
    obtain ⟨N,hN⟩ := ih (k+1)
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (ht k).choose_spec.cauchySeq (ε/2) (by positivity)
    refine ⟨max N M,fun i hi j hj s hs hs' => ?_⟩
    apply integrate_error (f:=fun x => jet k i (t+x)-jet k j (t+x))
      (f':=fun x => jet (k+1) i (t+x)-jet (k+1) j (t+x)) _ hε.le _ _ hs hs'
    · intro x
      have ha (L : ℕ) : HasDerivAt (fun y => jet k L (t+y)) (jet (k+1) L (t+x)) x := by
        simpa only [mul_one,Function.comp_def] using! (jet_deriv k L (t+x)).comp x ((hasDerivAt_id' x).const_add t)
      exact (ha i).sub (ha j)
    · have h := hM i (by omega) j (by omega)
      rw [Real.dist_eq] at h
      simpa only [add_zero] using h.le
    · rw [show k+(r+1) = (k+1)+r by omega]
      exact hN i (by omega) j (by omega)

theorem mon_bound (k r : ℕ) (hs : 0 ≤ s) :
    mon (bound (k+r)) r s ≤ (2 * 65536 * 512^k * k.factorial) * (512*s)^r := by
  have hfac : ((k+r).factorial:ℝ) ≤ 2^(k+r)*k.factorial*r.factorial := by
    have hh := Nat.choose_mul_factorial_mul_factorial (show k ≤ k+r by omega)
    rw [Nat.add_sub_cancel_left] at hh
    exact_mod_cast (show (k+r).factorial ≤ 2^(k+r)*k.factorial*r.factorial by
      rw [← hh];gcongr;exact Nat.choose_le_two_pow _ _)
  unfold mon bound
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * (65536 * 256^(k+r) * (2^(k+r)*k.factorial*r.factorial)) * s^r := by gcongr
    _ = _ := by rw [show (512:ℝ) = 2*256 by norm_num];simp only [mul_pow,pow_add];ring

theorem advance (ht : Ready t) (hs : 0 ≤ s) (hs' : s ≤ 1/1024) : Ready (t+s) := by
  intro k
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 512*s by positivity) (by linarith : 512*s < 1)).const_mul
      (2 * 65536 * 512^k * (k.factorial:ℝ))
  rw [mul_zero] at hh
  obtain ⟨r,hr⟩ := (hh.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  obtain ⟨N,hN⟩ := error_order ht (show 0 < ε/2 by positivity) k r
  refine ⟨N,fun L hL M hM => ?_⟩
  rw [Real.dist_eq]
  exact (hN L hL M hM s hs (by linarith)).trans_lt
    (by linarith only [hr,mon_bound k r hs])

theorem all_times (ht : 0 ≤ t) : Ready t := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1024*t)
  suffices h : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → 1024*s ≤ n → Ready s from h m t ht hm.le
  intro n
  induction n with
  | zero =>
    intro s hs h
    rw [Nat.cast_zero] at h
    rw [show s = 0 by linarith];exact jet_zero
  | succ n ih =>
    intro s hs h
    rw [Nat.cast_succ] at h
    rcases le_total s (1/1024) with h'|h'
    · simpa only [zero_add] using advance (t:=0) jet_zero hs h'
    have hh := ih (s-1/1024) (by linarith) (by linarith)
    simpa only [sub_add_cancel] using advance hh (by norm_num : (0:ℝ) ≤ 1/1024) le_rfl

end Cycles.Optic
