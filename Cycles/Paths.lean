module

public import Cycles.Average
public import Cycles.Bose

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Rank

theorem names {L N : ℕ} {s t : State L} {b : Bit L} (X Y : Path.Seats s N)
    (h : Hop s t b) :
    Path.ways s N * Path.multiplicity s = N.factorial ∧
    Fintype.card {π : Perm N // Path.joins X.val Y.val π} = Path.multiplicity s ∧
    (∑ i, ∑ U : Path.Seats t N, if Path.moves ⟨s,X⟩ ⟨t,U⟩ b i then (1:ℕ) else 0) =
      (s.n (Path.dep s b)).val ∧
    Path.ways t N * (t.n (Path.arr s b)).val = Path.ways s N * (s.n (Path.dep s b)).val :=
  ⟨Path.ways_mul (Path.size X),Path.seam_card X Y,Path.route_count X h,
    Path.ways_step h (Path.size X)⟩

theorem positive_paths (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) :
    0 < Z L t r ∧
    (∀ (N k : ℕ) (x : Path.Named L N) π (w : Path.Trail L N k),
      0 ≤ Path.coeff x.1 t r k * Path.closed x π w) ∧
    (∀ s : State L, HasSum (fun k => Path.coeff s t r k *
      Path.slice s (number s) a (fun _ _ _ => 1) k) (heat t (K L r) s s)) ∧
    HasSum (Path.layer L t r a (fun _ _ _ => 1)) (Z L t r) ∧
    Path.average L t r a (fun _ _ _ => 1) = 1 :=
  ⟨Z_pos _ _ ht, fun _ _ _ _ _ => mul_nonneg (Path.coeff_nonneg _ ht _ _)
    (Path.closed_nonneg _ _ _), fun _ => Path.slice_sum rfl t r a,
    Path.grand_sum _ _ _ _,Path.normalized _ ht _ _⟩

theorem winding_path {L N k : ℕ} (a : Bool) (x : Path.Named L N) (π : Perm N)
    (w : Path.Trail L N k) (h : Path.closed x π w ≠ 0) :
    (∀ C ∈ cycles π, ∃ z : ℤ, Path.wind L (Path.travel a x w) C = (z:ℝ)) ∧
    (∑ C ∈ cycles π, Path.wind L (Path.travel a x w) C) = 0 :=
  ⟨fun _ hC => Path.integral_wind a h hC,Path.total_wind a h⟩

theorem winding_trace (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) (u v : ℝ) :
    Summable (Path.layer L t r a (Path.single L u)) ∧
    Summable (Path.layer L t r a (Path.cross L u v)) ∧
    Path.I L t r a 0 + Path.J L t r a 0 0 = 0 :=
  ⟨(Path.grand L ht r a (Path.single_growth L u)).summable,
   (Path.grand L ht r a (Path.cross_growth L u v)).summable,Path.IJ _ _ _ _⟩

end Cycles
