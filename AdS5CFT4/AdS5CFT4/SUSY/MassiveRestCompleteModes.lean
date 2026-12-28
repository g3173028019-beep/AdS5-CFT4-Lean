import AdS5CFT4.SUSY.MassiveRestActive
import AdS5CFT4.SUSY.MassiveRestUnitary
/-! Inverse of the actual rest-frame oscillator change of basis.
All original Q labels lie in the up/down pairs; no unseen charge
directions contribute to the positive Clifford state count. In a
positive representation a zero-gap mode vanishes, every other
mode equals a positive square root times its normalized operator. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
lemma flip_twice(i:Two):flip (flip i)=i:=by fin_cases i <;>simp [flip]
theorem charge_covered(i:Charge):(∃p:Pair,up p=i)∨(∃p:Pair,down p=i):=by
 rcases i with ⟨b,a,c⟩
 fin_cases a
 · exact Or.inl ⟨(b,c),rfl⟩
 · exact Or.inr ⟨(b,flip c),by simp [down,flip_twice]⟩
variable {A:Type*} [Ring A] [Algebra ℂ A]
theorem inverse_lower_up{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p:Pair):
 lowering D p true+lowering D p false=D.q (up p):=by
 unfold lowering;norm_num [modeSign];module
theorem inverse_lower_down{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p:Pair):
 pairSign p • (lowering D p true-lowering D p false)=D.qb (down p):=by
 rcases p with ⟨b,a⟩
 fin_cases a <;>norm_num [lowering,modeSign,pairSign,eps,flip] <;>module
theorem inverse_raise_up{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p:Pair):
 raising D p true+raising D p false=D.qb (up p):=by
 unfold raising;norm_num [modeSign];module
theorem inverse_raise_down{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p:Pair):
 pairSign p • (raising D p true-raising D p false)=D.q (down p):=by
 rcases p with ⟨b,a⟩
 fin_cases a <;>norm_num [raising,modeSign,pairSign,eps,flip] <;>module
theorem undo_scale_minus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r:Active M z):
 ((Real.sqrt (gap M z r):ℝ):ℂ) • unitMinus D r=Aminus D r:=by
 unfold unitMinus normalScale
 have R:((Real.sqrt (gap M z r):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 (active_pos r)).ne'
 rw [smul_smul,mul_inv_cancel₀ R,one_smul]
theorem undo_scale_plus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r:Active M z):
 ((Real.sqrt (gap M z r):ℝ):ℂ) • unitPlus D r=Aplus D r:=by
 unfold unitPlus normalScale
 have R:((Real.sqrt (gap M z r):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 (active_pos r)).ne'
 rw [smul_smul,mul_inv_cancel₀ R,one_smul]
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem exhaustive_modes{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 {v:V}(hv:v≠0)(r:Mode):
 (Aminus D r=0∧Aplus D r=0)∨
 ∃s:Active M z,s.val=r∧
  Aminus D r=((Real.sqrt (gap M z r):ℝ):ℂ) • unitMinus D s∧
  Aplus D r=((Real.sqrt (gap M z r):ℝ):ℂ) • unitPlus D s:=by
 by_cases H:gap M z r=0
 · exact Or.inl (null_mode D h r H)
 · have P:0<gap M z r:=lt_of_le_of_ne (gap_nonneg D h r hv) (Ne.symm H)
   let s:Active M z:=⟨r,(mem_active _ _ _).2 P⟩
   exact Or.inr ⟨s,rfl,(undo_scale_minus D s).symm,(undo_scale_plus D s).symm⟩
#print axioms charge_covered
#print axioms inverse_lower_down
#print axioms inverse_raise_down
#print axioms exhaustive_modes
end AdS5CFT4.SUSY.MassiveRest
