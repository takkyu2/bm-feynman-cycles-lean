module

public import Cycles.Halves

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm Reflect
variable {n d k : ℕ} {u : Vec (Fin n)} {t : ℝ}

variable [NeZero n] [NeZero d]

def segment (i : Fin n) := zed i * zed (next i)

theorem segment_pair (h : n = 2*d) (i : Fin d) :
    Generator (halves h) (segment (west h i) + segment (east h (next i))) := by
  by_cases hi : i.val+1 = d
  · have hw : next (west h i) = east h i := by
      apply Fin.ext;rw [next_val,ite_eq_right (by simp only [west];omega)]
      simp only [west,east];omega
    have he : next i = 0 := by apply Fin.ext;rw [next_val,ite_eq_left hi,Fin.val_zero]
    have hx : next (east h 0) = west h 0 := by
      apply Fin.ext;rw [next_val,ite_eq_left (by simp only [east,Fin.val_zero];omega)];rfl
    rw [segment,segment,hw,he,hx,west_z,west_z,east_z,east_z,duo_mul,duo_mul,
      mul_one,one_mul,mul_one,one_mul]
    exact Generator.crossing ((Cone.square _ _).add (Cone.square _ _))
  have hw : next (west h i) = west h (next i) := by
    apply Fin.ext;rw [next_val,ite_eq_right (by simp only [west];omega)]
    simp only [west,next_val,ite_eq_right hi]
  have he : next (east h (next i)) = east h i := by
    apply Fin.ext;rw [next_val];simp only [east,next_val];split_ifs <;> omega
  rw [segment,segment,hw,he,zz_comm (east h _),west_z,west_z,east_z,east_z,
    duo_mul,duo_mul,mul_one]
  exact Generator.local_term (halves h) (zed i * zed (next i))

theorem generator (h : n = 2*d) : Generator (halves h) (-ringH n) := by
  have he : (∑ i, segment (east h (next i))) = ∑ i, segment (east h i) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => segment (east h i))
  rw [ringH,ising,neg_neg,sum_add_distrib,sum_halves h,sum_halves h (fun i => ex i)]
  change Generator (halves h)
    ((∑ i, segment (west h i)) + (∑ i, segment (east h i)) +
     ((∑ i, ex (west h i)) + (∑ i, ex (east h i))))
  rw [← he,← sum_add_distrib,← sum_add_distrib]
  refine Generator.add (Generator.sum _ (fun i _ => segment_pair h i))
    (Generator.sum _ (fun i _ => ?_))
  rw [west_x,east_x];exact Generator.local_term _ _

theorem cone_prop (h : n = 2*d) (ht : 0 ≤ t) :
    Cone (halves h) (propagate (ringH n) (base n) t) := by
  have hg := (generator h).exp ht
  rw [smul_neg,← neg_smul] at hg
  exact hg.scale (Real.exp_pos _).le

omit [NeZero d] in
theorem Ground.gap (hu : Ground n u) : Gap (ringH n) (base n) u (1/(n:ℝ)) :=
  ⟨ising_sym _,hu.2.1,hu.2.2.2.1,div_pos one_pos (count_pos _),hu.2.2.2.2.2⟩

theorem Ground.cone (hu : Ground n u) (h : n = 2*d) :
    Cone (halves h) (vecMulVec u u) :=
  Cone.closed hu.gap.vacuum_limit ((eventually_ge_atTop 0).mono fun _ ht => cone_prop h ht)

theorem Ground.sandwich (hu : Ground n u) (h : n = 2*d) (ht : 0 ≤ t) (A : Mat (Fin d))
    (ha : Aᵀ = A ∨ Aᵀ = -A) :
    |(duo (halves h) A 1 *ᵥ u) ⬝ᵥ
      propagate (ringH n) (base n) t *ᵥ (duo (halves h) 1 A *ᵥ u)| ≤
    |(duo (halves h) A 1 *ᵥ u) ⬝ᵥ (duo (halves h) 1 A *ᵥ u)| :=
  Reflect.sandwich u (hu.cone h) (cone_prop h ht) (prop_symm hu.gap.1 _ _)
    (prop_fixed hu.gap.1 hu.2.2.2.1 t) A ha

end Cycles.Spin
