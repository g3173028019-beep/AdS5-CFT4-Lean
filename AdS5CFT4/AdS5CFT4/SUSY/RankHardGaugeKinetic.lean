import AdS5CFT4.Gauge.Connection
import Mathlib
/-! Independent local derivative-mixing derivation for the original
background Feynman gauge of arXiv:1611.04603 §§2.1--2.2.
Use its negative Nahm pole B=−t/z (earlier positive-pole
orientation flips the radial gauge fluctuation sign, not masses).
Original kinetic −½tr(D_zΦ)² and G=∂z A+i[a,B] convention;
the boundary total derivative is kept explicitly. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Complex AdS5CFT4.Gauge
abbrev CMat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
variable {N:ℕ}
lemma hard_trace_cyclic(A B C:CMat N):
 trace (bracket A B*C)=trace (A*bracket B C):=by
 unfold bracket
 rw [sub_mul,mul_sub,trace_sub,trace_sub,Matrix.mul_assoc A B C,
    Matrix.mul_assoc B A C,trace_mul_comm B (A*C),Matrix.mul_assoc A C B]
lemma hard_flip(A B:CMat N):bracket A B= -bracket B A:=by unfold bracket;abel
def crossKin(A B dB a da:CMat N):ℂ:=
 I*(trace (bracket A B*da)+trace (bracket A a*dB))
def crossGF(dA B a:CMat N):ℂ:= -I*trace (dA*bracket a B)
def boundaryD(A dA a da B dB:CMat N):ℂ:=
 I*(trace (dA*bracket a B)+trace (A*bracket da B)+trace (A*bracket a dB))
theorem kinetic_cross_read(A B dB a da:CMat N):
 -trace ((da-I•bracket A B)^2+dB*((-I)•bracket A a)+((-I)•bracket A a)*dB)/2
 = -trace (da^2)/2+trace ((bracket A B)^2)/2+crossKin A B dB a da:=by
 unfold crossKin
 simp only [pow_two,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
   trace_add,trace_sub,trace_smul,smul_eq_mul]
 rw [Complex.I_mul_I,trace_mul_comm da (bracket A B),trace_mul_comm dB (bracket A a)]
 ring
theorem gauge_cross_read(dA B a:CMat N):
 -trace ((dA+I•bracket a B)^2)/2=
  -trace (dA^2)/2+trace ((bracket a B)^2)/2+crossGF dA B a:=by
 unfold crossGF
 simp only [pow_two,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
   trace_add,trace_smul,smul_eq_mul]
 rw [Complex.I_mul_I,trace_mul_comm (bracket a B) dA]
 ring
theorem cancellation(A dA a da B dB:CMat N):
 crossKin A B dB a da+crossGF dA B a+boundaryD A dA a da B dB
   =2*I*trace (bracket A a*dB):=by
 unfold crossKin crossGF boundaryD
 rw [hard_trace_cyclic A B da,hard_trace_cyclic A a dB]
 rw [hard_flip B da,Matrix.mul_neg,trace_neg]
 ring
def qJet(A D:CMat N)(t:ℝ):CMat N:=A+(t:ℂ)•D
def bdy(A a B:CMat N):ℂ:=I*trace (A*bracket a B)
lemma boundary_exact(A dA a da B dB:CMat N)(t:ℝ):
 bdy (qJet A dA t) (qJet a da t) (qJet B dB t)=
 bdy A a B+(t:ℂ)*boundaryD A dA a da B dB+
 (t:ℂ)^2*(bdy dA da B+bdy dA a dB+bdy A da dB)+(t:ℂ)^3*bdy dA da dB:=by
 unfold bdy qJet boundaryD bracket
 simp only [mul_add,add_mul,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
   trace_add,trace_sub,trace_smul,smul_eq_mul]
 ring
theorem actual_boundary_jet(A dA a da B dB:CMat N):
 HasDerivAt (fun t:ℝ=>(bdy (qJet A dA t) (qJet a da t) (qJet B dB t)).re)
   (boundaryD A dA a da B dB).re 0:=by
 have H:(fun t:ℝ=>(bdy (qJet A dA t) (qJet a da t) (qJet B dB t)).re)=
   fun t=> (bdy A a B).re+t*(boundaryD A dA a da B dB).re+
      t^2*(bdy dA da B+bdy dA a dB+bdy A da dB).re+t^3*(bdy dA da dB).re:=by
  funext t
  rw [boundary_exact]
  simp [Complex.add_re,←Complex.ofReal_pow,Complex.ofReal_mul]
 rw [H]
 have D:=(((hasDerivAt_const (0:ℝ) (bdy A a B).re).add
   ((hasDerivAt_id' (0:ℝ)).mul_const (boundaryD A dA a da B dB).re)).add
   ((hasDerivAt_pow 2 (0:ℝ)).mul_const (bdy dA da B+bdy dA a dB+bdy A da dB).re)).add
   ((hasDerivAt_pow 3 (0:ℝ)).mul_const (bdy dA da dB).re)
 convert D using 1 <;>norm_num
theorem pole_jet{z:ℝ}(Z:0<z):
 HasDerivAt (fun t:ℝ=> -t⁻¹) ((z^2)⁻¹) z:=by
 have H:=(hasDerivAt_inv Z.ne').neg
 change HasDerivAt (fun t:ℝ=> -t⁻¹) _ z at H
 simpa using H
theorem actual_mixed_source(A a T:CMat N)(z:ℝ):
 2*I*trace (bracket A a*((((z:ℂ)^2)⁻¹)•T))=
 ((z:ℂ)^2)⁻¹*I*(trace (a*bracket T A)-trace (A*bracket T a)):=by
 have J:trace (a*bracket T A)=trace (bracket A a*T):=by
  rw [←hard_trace_cyclic a T A,trace_mul_comm (bracket a T) A,←hard_trace_cyclic A a T]
 have K:trace (A*bracket T a)=-trace (bracket A a*T):=by
  rw [hard_flip T a,Matrix.mul_neg,trace_neg,hard_trace_cyclic A a T]
 rw [Matrix.mul_smul,trace_smul,smul_eq_mul,J,K]
 ring
#print axioms kinetic_cross_read
#print axioms gauge_cross_read
#print axioms cancellation
#print axioms actual_boundary_jet
#print axioms actual_mixed_source
end AdS5CFT4.SUSY.RankHard
