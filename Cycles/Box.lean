module

public import Mathlib

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Box

/- Double box averages. No Green function, spectral estimate or regularity
of the torus is needed. All inequalities are finite-sum identities. -/

variable {X : Type*} [AddCommGroup X] {d e : X} {m : ℕ} {f g : X → ℝ} {B : ℝ}

def diff (d : X) (f : X → ℝ) (x : X) := f (x+d) - f x

def avg (d : X) (m : ℕ) (f : X → ℝ) (x : X) :=
  (∑ i ∈ range m, f (x + i • d)) / m

def half (d : X) (f : X → ℝ) (x : X) := (f x + f (x+d)) / 2

def smooth (u v : X) (m : ℕ) (f : X → ℝ) :=
  avg u m (avg u m (avg v m (avg v m f)))

def Small (B : ℝ) (f : X → ℝ) := ∀ x, |f x| ≤ B

omit [AddCommGroup X] in
theorem Small.add {C : ℝ} (hf : Small B f) (hg : Small C g) :
    Small (B+C) (f+g) := fun x => (abs_add_le _ _).trans (add_le_add (hf x) (hg x))

omit [AddCommGroup X] in
theorem Small.sub {C : ℝ} (hf : Small B f) (hg : Small C g) :
    Small (B+C) (f-g) := fun x => (abs_sub _ _).trans (add_le_add (hf x) (hg x))

theorem avg_sub (d : X) (m : ℕ) (f g : X → ℝ) :
    avg d m (f-g) = avg d m f - avg d m g := by
  funext x
  simp only [avg, Pi.sub_apply, sum_sub_distrib, sub_div]

theorem avg_add (d : X) (m : ℕ) (f g : X → ℝ) :
    avg d m (f+g) = avg d m f + avg d m g := by
  funext x
  simp only [avg, Pi.add_apply, sum_add_distrib, add_div]

theorem avg_comm (d e : X) (m n : ℕ) (f : X → ℝ) :
    avg d m (avg e n f) = avg e n (avg d m f) := by
  funext x
  simp only [avg,← sum_div]
  rw [div_right_comm, sum_comm]
  simp only [add_assoc,add_comm,add_left_comm]

theorem avg_half (d e : X) (m : ℕ) (f : X → ℝ) :
    avg d m (half e f) = half e (avg d m f) := by
  funext x
  simp only [avg, half, ← sum_div, sum_add_distrib, ← add_div]
  rw [div_right_comm]
  simp only [add_assoc,add_comm]

theorem avg_diff (d e : X) (m : ℕ) (f : X → ℝ) :
    avg d m (diff e f) = diff e (avg d m f) := by
  funext x
  simp only [avg, diff, sum_sub_distrib, sub_div]
  simp only [add_assoc,add_comm]

theorem avg_twice (d : X) (m : ℕ) (f : X → ℝ) :
    avg d (2*m) f = half (m • d) (avg d m f) := by
  funext x
  simp only [avg, half, two_mul, sum_range_add, add_smul, add_assoc, Nat.cast_add]
  rw [← add_div, ← div_mul_eq_div_div, mul_two]

theorem smooth_twice (u v : X) (m : ℕ) (f : X → ℝ) :
    smooth u v (2*m) f =
      half (m • v) (half (m • v) (half (m • u) (half (m • u) (smooth u v m f)))) := by
  simp only [smooth, avg_twice, avg_half]

theorem smooth_one (u v : X) (f : X → ℝ) : smooth u v 1 f = f := by
  funext x
  simp [smooth,avg]

theorem Small.half (hf : Small B f) (d : X) : Small B (half d f) := by
  intro x
  rw [Box.half, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (abs_add_le _ _).trans ((add_le_add (hf x) (hf _)).trans_eq (mul_two _).symm)

theorem Small.avg (hf : Small B f) (d : X) (hm : 0 < m) : Small B (avg d m f) := by
  intro x
  rw [Box.avg,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hf (x+i • d)).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem Small.smooth (hf : Small B f) (u v : X) (hm : 0 < m) :
    Small B (smooth u v m f) := (((hf.avg v hm).avg v hm).avg u hm).avg u hm

theorem edge (d : X) (m : ℕ) (f : X → ℝ) (x : X) :
    avg d m (diff d f) x = (f (x+m • d)-f x) / m := by
  have he := sum_range_sub (fun i : ℕ => f (x+i • d)) m
  simp only [succ_nsmul,← add_assoc,zero_smul,add_zero] at he
  simp only [avg,diff,he]

theorem Small.edge (hf : Small B f) (d : X) (m : ℕ) :
    Small ((B+B)/m) (Box.avg d m (diff d f)) := by
  intro x
  rw [Box.edge,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hf _) (hf _))) (by positivity)

theorem twice_edge (hf : Small 1 f) (u v : X) (m : ℕ) :
    Small (4/(m:ℝ)^2) (avg u m (avg v m (diff u (diff v f)))) := by
  rw [avg_diff v u]
  have h := (hf.edge v m).edge u m
  rwa [show (4:ℝ)/(m:ℝ)^2 = ((1+1)/(m:ℝ)+(1+1)/(m:ℝ))/m by ring]

theorem xx (hf : Small 1 f) (u v : X) (hm : 0 < m) :
    Small (4/(m:ℝ)^2) (smooth u v m (diff u (diff u f))) := by
  simp only [smooth,avg_diff v u]
  exact twice_edge ((hf.avg v hm).avg v hm) u u m

theorem xy (hf : Small 1 f) (u v : X) (hm : 0 < m) :
    Small (4/(m:ℝ)^2) (smooth u v m (diff u (diff v f))) := by
  unfold smooth
  rw [avg_comm u v m m (avg v m (diff u (diff v f)))]
  exact ((twice_edge hf u v m).avg v hm).avg u hm

theorem yy (hf : Small 1 f) (u v : X) (hm : 0 < m) :
    Small (4/(m:ℝ)^2) (smooth u v m (diff v (diff v f))) :=
  ((twice_edge hf v v m).avg u hm).avg u hm

theorem residual {A B R C D E : X → ℝ} (u v : X) (hm : 0 < m)
    (hC : Small 1 C) (hD : Small 1 D) (hE : Small 1 E)
    (h : A - B - R = diff u (diff u C) + diff u (diff v D) + diff v (diff v E)) :
    Small (12/(m:ℝ)^2) (smooth u v m A - smooth u v m B - smooth u v m R) := by
  have hx := ((xx hC u v hm).add (xy hD u v hm)).add (yy hE u v hm)
  rw [show (12:ℝ)/(m:ℝ)^2 = 4/m^2 + 4/m^2 + 4/m^2 by ring]
  have he : smooth u v m A - smooth u v m B - smooth u v m R =
      smooth u v m (diff u (diff u C)) + smooth u v m (diff u (diff v D)) +
        smooth u v m (diff v (diff v E)) := by
    have he := congrArg (smooth u v m) h
    simpa only [smooth,avg_add,avg_sub] using he
  rw [he]
  exact hx

end Cycles.Box
