module

public import Cycles.Kernel

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Kernel

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem reindex_le {S : Set X} {f : X → Y} (hf : Set.InjOn f S) {a : X → ℝ} {b : Y → ℝ}
    (h₁ : ∀ x, x ∉ S → a x = 0) (h₂ : ∀ x ∈ S, a x ≤ b (f x))
    (h₃ : ∀ y, 0 ≤ b y) : ∑ x, a x ≤ ∑ y, b y := by
  let U := univ.filter (· ∈ S)
  have he : ∑ x ∈ U, a x = ∑ x, a x := sum_subset (filter_subset _ _) (fun x _ h =>
    h₁ x fun hx => h (mem_filter.mpr ⟨mem_univ x,hx⟩))
  rw [← he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (U.image f))
    fun y _ _ => h₃ y)
  rw [sum_image (hf.mono (fun _ h => (mem_filter.mp h).2))]
  exact sum_le_sum fun x h => h₂ x (mem_filter.mp h).2

/-- A subset of a finite nonnegative kernel. Missing transitions can only
decrease the entries. The larger state space need not have the same size. -/
theorem restricted_pow {S : Set X} {f : X → Y} (hf : Set.InjOn f S)
    {A : Matrix X X ℝ} {B : Matrix Y Y ℝ}
    (hs : ∀ x ∈ S, ∀ z, z ∉ S → A x z = 0)
    (he : ∀ x ∈ S, ∀ z ∈ S, A x z = B (f x) (f z)) (hn : ∀ y z, 0 ≤ B y z)
    (n : ℕ) (x : X) (hx : x ∈ S) (z : X) (hz : z ∈ S) :
    (A^n) x z ≤ (B^n) (f x) (f z) := by
  induction n generalizing x with
  | zero =>
    simp [Matrix.one_apply, hf.eq_iff hx hz]
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    apply reindex_le hf
    · intro y hy;rw [hs x hx y hy,zero_mul]
    · intro y hy;rw [he x hx y hy]
      exact mul_le_mul_of_nonneg_left (ih y hy) (hn _ _)
    · exact fun y => mul_nonneg (hn _ _) (entries_pow_nonneg hn _ _ _)

theorem offdiag_exp {A : Matrix X X ℝ} (ha : ∀ x z, x ≠ z → 0 ≤ A x z) :
    (∀ x z, 0 ≤ exp A x z) ∧ (∀ x, 0 < exp A x x) := by
  let c := ∑ z, |A z z|
  have h (x z) : 0 ≤ (A + c • (1:Matrix X X ℝ)) x z := by
    by_cases e : x = z
    · subst z
      have hc : |A x x| ≤ c := single_le_sum (f:=fun y => |A y y|) (fun _ _ => abs_nonneg _) (mem_univ _)
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      linarith [neg_le_abs (A x x)]
    simpa [Matrix.one_apply,e] using ha x z e
  constructor
  · intro x z
    have hh := exp_entry_nonneg h x z
    rw [exp_shift,Matrix.smul_apply,smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right hh (Real.exp_pos _)
  intro x
  have hh := zero_lt_one.trans_le (exp_entry_diag h x)
  rw [exp_shift,Matrix.smul_apply,smul_eq_mul] at hh
  exact pos_of_mul_pos_right hh (Real.exp_pos _).le

theorem compress {S : Set X} {f : X → Y} (hf : Set.InjOn f S)
    {A : Matrix X X ℝ} {B : Matrix Y Y ℝ}
    (hs : ∀ x ∈ S, ∀ z, z ∉ S → A x z = 0)
    (he : ∀ x ∈ S, ∀ z ∈ S, A x z = B (f x) (f z))
    (hn : ∀ y z, y ≠ z → 0 ≤ B y z)
    (x : X) (hx : x ∈ S) (z : X) (hz : z ∈ S) :
    exp A x z ≤ exp B (f x) (f z) := by
  let c := ∑ y, |B y y|
  let A' := A + c • (1:Matrix X X ℝ)
  let B' := B + c • (1:Matrix Y Y ℝ)
  have h (y z) : 0 ≤ B' y z := by
    by_cases e : y = z
    · subst z
      have hc : |B y y| ≤ c := single_le_sum (f:=fun t => |B t t|) (fun _ _ => abs_nonneg _) (mem_univ _)
      simp only [B',Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      linarith [neg_le_abs (B y y)]
    simpa [B',Matrix.one_apply,e] using hn y z e
  have ha : ∀ x ∈ S, ∀ z, z ∉ S → A' x z = 0 := by
    intro i hi j hj
    have hne : i ≠ j := fun hj' => hj (hj' ▸ hi)
    simp [A',hs i hi j hj,hne]
  have hb : ∀ x ∈ S, ∀ z ∈ S, A' x z = B' (f x) (f z) := by
    intro i hi j hj
    simp only [A',B',Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,he i hi j hj,
      hf.eq_iff hi hj]
  have hh : exp A' x z ≤ exp B' (f x) (f z) :=
    hasSum_le (fun n => mul_le_mul_of_nonneg_left (restricted_pow hf ha hb h n x hx z hz)
      (by positivity)) (matrix_series_entry A' x z) (matrix_series_entry B' (f x) (f z))
  simp only [A',B',exp_shift,Matrix.smul_apply,smul_eq_mul] at hh
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp hh

end Cycles.Kernel
