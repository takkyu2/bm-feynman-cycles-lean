module

public import Cycles.Schur

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Spin

open Matrix Polar RForm
variable {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
variable {v u : Vec (Fin n)} {i j : Fin n}

open Real

theorem sine_pivot (a x y : ℝ) :
    sin (a-x)*sin (a+y) - sin a * sin (a+y-x) = -sin x * sin y := by
  simp only [sin_sub,cos_add,sin_add]
  linear_combination -sin x * sin y * Real.sin_sq_add_cos_sq a

theorem kernel_pivot (n : ℕ) (a x y : ℝ) :
    kernelZ n (a-x) * kernelZ n (a+y) - kernelZ n a * kernelZ n (a+y-x) =
      -sin (x * mesh n) * sin (y * mesh n) := by
  simpa only [kernelZ,theta,sub_add_eq_add_sub,add_right_comm a y (1/2),add_mul,sub_mul]
    using sine_pivot (theta n a) (x * mesh n) (y * mesh n)

def jumpZ (n : ℕ) (a : ℤ) (j : ℕ) : ℝ :=
  -(sin (j * mesh n))^2 / (kernelZ n (a-(j:ℝ)) * kernelZ n (a+(j:ℝ)))

def stepZ (n : ℕ) (a : ℤ) (k : ℕ) : ℝ :=
  entryZ n a * ∏ j ∈ range k, jumpZ n a (j+1)

variable [NeZero n]

theorem entry_pivot (a : ℤ) (i j : ℕ) :
    entryZ n ((a:ℝ)+j-i) - entryZ n (a-(i:ℝ)) / entryZ n a * entryZ n (a+(j:ℝ)) =
      (-sin (i * mesh n) / kernelZ n (a-(i:ℝ))) *
      (sin (j * mesh n) / kernelZ n (a+(j:ℝ)) * entryZ n ((a:ℝ)+j-i)) := by
  have hn := count_pos n
  have ha := kernel_nonzero (n := n) a
  have hi : kernelZ n (a-(i:ℝ)) ≠ 0 := by
    simpa only [Int.cast_sub,Int.cast_natCast] using kernel_nonzero (n := n) (a-i)
  have hj : kernelZ n (a+(j:ℝ)) ≠ 0 := by
    simpa only [Int.cast_add,Int.cast_natCast] using kernel_nonzero (n := n) (a+j)
  have hk : kernelZ n ((a:ℝ)+j-i) ≠ 0 := by
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_natCast] using kernel_nonzero (n := n) (a+j-i)
  unfold entryZ
  field_simp
  linarith only [kernel_pivot n a i j]

theorem table_step (a : ℤ) (k : ℕ) :
    (table n (k+1) a).det = stepZ n a k * (table n k a).det := by
  let f (i : Fin k) := -sin (i.succ.val * mesh n) / kernelZ n (a-(i.succ.val:ℝ))
  let g (i : Fin k) := sin (i.succ.val * mesh n) / kernelZ n (a+(i.succ.val:ℝ))
  have hp : table n (k+1) a 0 0 = entryZ n a := by simp [table]
  have hn : table n (k+1) a 0 0 ≠ 0 := by
    rw [hp,entryZ];exact div_ne_zero one_ne_zero (mul_ne_zero (count_pos _).ne' (kernel_nonzero _))
  have hr (i : Fin k) : f i * g i = jumpZ n a (i.val+1) := by
    rw [jumpZ];change -(sin _)/_ * (sin _/_) = _
    rw [div_mul_div_comm,neg_mul,← sq];rfl
  rw [schur_product _ hn (table n k a) f g,hp,stepZ]
  · simp only [hr,Fin.prod_univ_eq_prod_range (fun j => jumpZ n a (j+1))]
  intro i j
  simp only [table,of_apply,Fin.val_zero,Nat.cast_zero,add_zero,sub_zero]
  have h := entry_pivot (n := n) a i.succ.val j.succ.val
  rw [show (a:ℝ) + j.succ.val - i.succ.val = a+(j.val:ℝ)-i.val by
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one];ring] at h ⊢
  exact h

end Cycles.Spin
