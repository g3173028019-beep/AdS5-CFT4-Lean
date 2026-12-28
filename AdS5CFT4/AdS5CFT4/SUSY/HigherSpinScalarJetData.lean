import AdS5CFT4.SUSY.HigherSpinScalarColor
/-! A genuine finite SU(2), [0,2,0] selected nonzero classical
spin-two divergence candidate with actual polynomial jets.
The two explicit radial scalar residuals and their first derivatives
vanish, and the original gauge Euler equation holds. Independent
full scalar Euler identification is a separate small module. -/
noncomputable section
open Polynomial Matrix BigOperators
namespace AdS5CFT4.SUSY.HigherSpinScalar
open AdS5CFT4.Gauge
def f:P:=1+3*X+2*X^2+2*X^3
def g:P:=1+2*X^2+4*X^3
def testY:ScalarLabel→M:= ![aMat f,bMat g,0,0,0,0]
def testPol:ScalarLabel→P:= ![1,0,iu,0,0,0]
theorem test_null:(∑i:ScalarLabel,testPol i^2)=0:=by
 simp [testPol,Fin.sum_univ_succ,iu_sq]
theorem test_pol_actual:polarized testPol testY=aMat f:=by
 simp [polarized,testPol,testY,Fin.sum_univ_succ]
@[simp] lemma bracket_zero_left(U:M):bracket 0 U=0:=by simp [bracket]
@[simp] lemma bracket_zero_right(U:M):bracket U 0=0:=by simp [bracket]
@[simp] lemma bracket_self(U:M):bracket U U=0:=by simp [bracket]
lemma a_comm(h k:P):bracket (aMat h) (aMat k)=0:=by
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;> simp [bracket,aMat,Matrix.mul_apply,Fin.sum_univ_two] <;>ring
lemma b_comm(h k:P):bracket (bMat h) (bMat k)=0:=by
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;> simp [bracket,bMat,Matrix.mul_apply,Fin.sum_univ_two] <;>ring
lemma test_curvature(μ ν:Space):curv testChart zeroB μ ν=0:=by
 simp [curv,zeroB,bracket]
lemma zero_second:D2 testChart zeroB (0:M)=0:=by simp [D2,zero_derivative]
def fa:P:=derivative (derivative f)-4*f*g^2
def gb:P:=derivative (derivative g)-4*g*f^2
theorem test_gauge(ν:Space):euler testChart (weight euclidWeight) (pack zeroB testY) (.inl ν)=0:=by
 rw [euler_gauge]
 by_cases h:ν=0 <;>
  simp [test_curvature,zero_derivative,testY,Fin.sum_univ_succ,a_derivative,b_derivative,h,a_comm,b_comm]
theorem actual_residual_values:
 fa.eval 0=0 ∧ gb.eval 0=0 ∧ (derivative fa).eval 0=0 ∧ (derivative gb).eval 0=0:=by
 norm_num [fa,gb,f,g,derivative_add,derivative_sub,derivative_mul,derivative_pow]
lemma evalA(h:P)(he:h.eval 0=0):(aMat h).map (evalRingHom 0)=0:=by
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [aMat,he]
lemma evalB(h:P)(he:h.eval 0=0):(bMat h).map (evalRingHom 0)=0:=by
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [bMat,he]
theorem actual_nonzero_divergence:
 (∑μ:Space,testChart.partialD μ (current24 testChart zeroB (polarized testPol testY) μ 0)).eval 0= -288:=by
 rw [test_pol_actual,actual_divergence,a_second,a_derivative]
 simp only [↓reduceIte]
 rw [a_derivative]
 simp only [↓reduceIte,actual_a_pair]
 have C:curvatureForce testChart zeroB (aMat f) 0=0:=by
  simp [curvatureForce,test_curvature,pair]
 rw [C]
 norm_num [f,derivative_add,derivative_sub,derivative_mul,derivative_pow]
#print axioms test_null
#print axioms test_pol_actual
#print axioms test_gauge
#print axioms actual_residual_values
#print axioms actual_nonzero_divergence
end AdS5CFT4.SUSY.HigherSpinScalar
