module

public import Cycles.Probe
public import Cycles.Gauge
public import Cycles.Reference

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Probe

open Matrix RForm Real
variable {L : ℕ} {t r ν : ℝ} {a : Bool} {p q : Basis L}

def dipole (L : ℕ) (a : Bool) : Matrix (State L) (State L) ℝ := diagonal (pol a)
def velocity (L : ℕ) (r : ℝ) (a : Bool) := K L r * dipole L a - dipole L a * K L r

theorem Valid.frame (hp : Valid r p) : Frame (K L r) p.1 p.2 := hp

theorem valid (L : ℕ) (r : ℝ) : Valid r (chosen L r) := by
  obtain ⟨U,d,h⟩ := RForm.split (K_symm L r)
  exact Classical.epsilon_spec (p:=Valid r) (show ∃ p : Basis L, Valid r p from ⟨(U,d),h⟩)

theorem dipole_t (L : ℕ) (a : Bool) : (dipole L a)ᵀ = dipole L a := diagonal_transpose _

theorem velocity_t (L : ℕ) (r : ℝ) (a : Bool) : (velocity L r a)ᵀ = -velocity L r a := by
  have hs : (K L r)ᵀ = K L r := K_symm L r
  rw [velocity,transpose_sub,transpose_mul,transpose_mul,dipole_t,hs,neg_sub]

theorem velocity_entry (r : ℝ) (a : Bool) (x y : State L) :
    velocity L r a y x = (pol a x - pol a y) * K L r x y := by
  have hs : K L r y x = K L r x y := congrFun (congrFun (K_symm L r) x) y
  rw [velocity,Matrix.sub_apply,dipole,mul_diagonal,diagonal_mul,hs];ring

theorem current_eq (r : ℝ) (a : Bool) (x y : State L) :
    current L r a y x = Complex.I * (velocity L r a y x:ℂ) := by
  rw [current,of_apply,velocity_entry,Complex.ofReal_mul,mul_assoc]

theorem contact_eq (L : ℕ) (r : ℝ) (a : Bool) :
    contact L r a = dipole L a * velocity L r a - velocity L r a * dipole L a := by
  ext y x
  rw [contact,of_apply,dipole,Matrix.sub_apply,diagonal_mul,mul_diagonal,velocity_entry]
  ring

theorem dipole_pair (p : Basis L) (a : Bool) (i j : State L) :
    Pentry p a i j = Pentry p a j i := by
  change _ ⬝ᵥ dipole L a *ᵥ _ = _
  rw [move,dipole_t,dotProduct_comm];rfl

theorem velocity_pair (hp : Valid r p) (a : Bool) (i j : State L) :
    p.1.col i ⬝ᵥ velocity L r a *ᵥ p.1.col j = (p.2 i - p.2 j) * Pentry p a i j := by
  have hs : (K L r)ᵀ = K L r := K_symm L r
  rw [velocity,sub_mulVec,dotProduct_sub,← mulVec_mulVec,← mulVec_mulVec,move (K L r),
    hs,hp.frame.eigen,hp.frame.eigen,smul_dotProduct,mulVec_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,sub_mul]
  rfl

theorem current_pair (hp : Valid r p) (a : Bool) (i j : State L) :
    Jentry p r a i j = Complex.I * (((p.2 i - p.2 j) * Pentry p a i j:ℝ):ℂ) := by
  rw [← velocity_pair hp]
  simp only [Jentry,current_eq,dotProduct,mulVec,col_apply,Finset.mul_sum,Complex.ofReal_sum,
    Complex.ofReal_mul]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

theorem current_sq (hp : Valid r p) (a : Bool) (i j : State L) :
    ‖Jentry p r a i j‖^2 = (p.2 j - p.2 i)^2 * Pentry p a i j ^ 2 := by
  rw [current_pair hp,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,mul_pow,sub_sq_comm]

end Cycles.Probe
