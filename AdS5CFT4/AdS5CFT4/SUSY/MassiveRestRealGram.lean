import AdS5CFT4.SUSY.MassiveRestAlgebra
/-! Actual Hermitian real combinations of the diagonal complex
charges: X=A+A†, Y=i(A−A†), with both real diagonal Gram entries
2(M±z). Distinct complex modes and X/Y cross entries vanish. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open Complex
abbrev Mode:=Pair×Bool
def gap(M:ℝ)(z:Two→ℝ)(r:Mode):ℝ:=M+(if r.2 then z r.1.1 else -z r.1.1)
lemma gap_read(M:ℝ)(z:Two→ℝ)(r:Mode):(gap M z r:ℂ)=(M:ℂ)+modeSign r.2*(z r.1.1:ℂ):=by
 rcases r with ⟨p,s⟩;cases s <;>simp [gap,modeSign]
variable {A:Type*} [Ring A] [Algebra ℂ A]
def Aminus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r:Mode):A:=lowering D r.1 r.2
def Aplus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r:Mode):A:=raising D r.1 r.2
theorem car_minus_minus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Mode):
 anti (Aminus D r) (Aminus D t)=0:=lower_lower D r.1 t.1 r.2 t.2
theorem car_plus_plus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Mode):
 anti (Aplus D r) (Aplus D t)=0:=raise_raise D r.1 t.1 r.2 t.2
theorem car_minus_plus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Mode):
 anti (Aminus D r) (Aplus D t)=if r=t then (gap M z r:ℂ) • (1:A) else 0:=by
 rcases r with ⟨p,s⟩;rcases t with ⟨q,t⟩
 simpa [Aminus,Aplus,gap_read] using lower_raise D p q s t
theorem car_plus_minus{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Mode):
 anti (Aplus D r) (Aminus D t)=if r=t then (gap M z r:ℂ) • (1:A) else 0:=by
 rw [anti_comm,car_minus_plus]
 by_cases H:r=t
 · subst t;simp
 · simp [H,Ne.symm H]
def realX{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r:Mode):A:=Aminus D r+Aplus D r
def realY{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r:Mode):A:=Complex.I • (Aminus D r-Aplus D r)
lemma anti_sub_left(x y z:A):anti (x-y) z=anti x z-anti y z:=by unfold anti;rw [sub_mul,mul_sub];abel
lemma anti_sub_right(x y z:A):anti x (y-z)=anti x y-anti x z:=by unfold anti;rw [mul_sub,sub_mul];abel
theorem real_xx{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Mode):
 anti (realX D r) (realX D t)=if r=t then (2*(gap M z r:ℂ)) • (1:A) else 0:=by
 unfold realX
 simp_rw [anti_add_left,anti_add_right,car_minus_minus,car_plus_plus,car_minus_plus,car_plus_minus]
 by_cases H:r=t <;>simp [H] <;>module
theorem real_yy{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Mode):
 anti (realY D r) (realY D t)=if r=t then (2*(gap M z r:ℂ)) • (1:A) else 0:=by
 unfold realY
 simp_rw [anti_smul_left,anti_smul_right,anti_sub_left,anti_sub_right,
   car_minus_minus,car_plus_plus,car_minus_plus,car_plus_minus,smul_smul,Complex.I_mul_I]
 by_cases H:r=t <;>simp [H] <;>module
theorem real_xy{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(r t:Mode):
 anti (realX D r) (realY D t)=0:=by
 unfold realX realY
 simp_rw [anti_smul_right,anti_add_left,anti_sub_right,car_minus_minus,car_plus_plus,car_minus_plus,car_plus_minus]
 abel_nf
 simp
#print axioms car_minus_plus
#print axioms real_xx
#print axioms real_yy
#print axioms real_xy
end AdS5CFT4.SUSY.MassiveRest
