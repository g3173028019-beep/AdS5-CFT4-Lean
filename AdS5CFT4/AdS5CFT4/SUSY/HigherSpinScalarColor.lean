import AdS5CFT4.SUSY.HigherSpinScalarEuler
import Mathlib.Algebra.Polynomial.Derivative
/-! Actual SU(2) two-flavor polynomial jets for the nonconservation
test. These are honest four-dimensional polynomial coefficient
fields depending on x0 alone; not independently assigned jets.
The matrices are anti-Hermitian on the real spatial slice with
real amplitudes. -/
noncomputable section
open Polynomial Matrix BigOperators
namespace AdS5CFT4.SUSY.HigherSpinScalar
open AdS5CFT4.Gauge
abbrev P:=ℂ[X]
abbrev M:=Colour 2 P
def testChart:Chart P where
 partialD μ:=if μ=0 then derivative.toAddMonoidHom else 0
 one' μ:=by by_cases h:μ=0 <;>simp [h]
 leibniz μ f g:=by by_cases h:μ=0 <;>simp [h,derivative_mul]
 commute' μ ν f:=by
  by_cases h:μ=0 <;>by_cases k:ν=0 <;>simp [h,k]
def zeroB:Connection 2 P:=fun _=>0
def iu:P:=C Complex.I
lemma iu_sq:iu^2= -1:=by rw [iu,←C_pow,Complex.I_sq];simp
def aMat(f:P):M:=!![iu*f,0;0,-iu*f]
def bMat(g:P):M:=!![0,g;-g,0]
@[simp] theorem a_zero:aMat 0=0:=by ext i j;fin_cases i <;>fin_cases j <;> simp [aMat]
@[simp] theorem b_zero:bMat 0=0:=by ext i j;fin_cases i <;>fin_cases j <;> simp [bMat]
lemma a_add(f g:P):aMat f+aMat g=aMat (f+g):=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [aMat,mul_add] <;>ring
lemma b_add(f g:P):bMat f+bMat g=bMat (f+g):=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [bMat] <;>ring
theorem true_doubleA(f g:P):
 bracket (bMat g) (bracket (bMat g) (aMat f))=aMat (-4*f*g^2):=by
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [bracket,aMat,bMat,Matrix.mul_apply,Fin.sum_univ_two] <;>ring
theorem true_doubleB(f g:P):
 bracket (aMat f) (bracket (aMat f) (bMat g))=bMat (-4*g*f^2):=by
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [bracket,aMat,bMat,Matrix.mul_apply,Fin.sum_univ_two] <;>
  first | linear_combination 4*g*f^2*iu_sq | linear_combination -(4*g*f^2)*iu_sq
theorem actual_a_pair(f g:P):pair (aMat f) (aMat g)= -2*f*g:=by
 simp [pair,aMat,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
 linear_combination 2*f*g*iu_sq
lemma d_iu:derivative iu=0:=by simp [iu]
theorem a_derivative(f:P)(μ:Space):
 cov testChart zeroB μ (aMat f)=if μ=0 then aMat (derivative f) else 0:=by
 ext i j
 by_cases h:μ=0 <;>fin_cases i <;>fin_cases j <;>
  simp [cov,zeroB,bracket,entryD_apply,testChart,h,aMat,derivative_mul,d_iu]
theorem b_derivative(g:P)(μ:Space):
 cov testChart zeroB μ (bMat g)=if μ=0 then bMat (derivative g) else 0:=by
 ext i j
 by_cases h:μ=0 <;>fin_cases i <;>fin_cases j <;>
  simp [cov,zeroB,bracket,entryD_apply,testChart,h,bMat]
lemma zero_derivative(μ:Space):cov testChart zeroB μ 0=0:=by simp [cov,bracket]
lemma a_second(f:P):D2 testChart zeroB (aMat f)=aMat (derivative (derivative f)):=by
 unfold D2
 have H(μ:Space):cov testChart zeroB μ (cov testChart zeroB μ (aMat f))=
  if μ=0 then aMat (derivative (derivative f)) else 0:=by
  by_cases h:μ=0 <;>simp [a_derivative,h,zero_derivative]
 simp [H]
lemma b_second(g:P):D2 testChart zeroB (bMat g)=bMat (derivative (derivative g)):=by
 unfold D2
 have H(μ:Space):cov testChart zeroB μ (cov testChart zeroB μ (bMat g))=
  if μ=0 then bMat (derivative (derivative g)) else 0:=by
  by_cases h:μ=0 <;>simp [b_derivative,h,zero_derivative]
 simp [H]
#print axioms true_doubleA
#print axioms true_doubleB
#print axioms actual_a_pair
#print axioms a_derivative
#print axioms b_derivative
#print axioms a_second
#print axioms b_second
end AdS5CFT4.SUSY.HigherSpinScalar
