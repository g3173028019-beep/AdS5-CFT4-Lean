import AdS5CFT4.SUSY.PWMMVectorAlgebra
/-! Actual spin-1/orbital cubic of the magnetic Hessian restricted
to a genuine orbital-Casimir eigenspace. The gauge-gradient kernel
is derived from commutators, not assigned by a character. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
variable {k:ℕ}
lemma curl_sub(k:ℕ)(a b:XYZ k):curl k (a-b)=curl k a-curl k b:=by
 rw [sub_eq_add_neg,show -b=(-1:ℂ) • b by simp,curl_add,curl_smul,neg_one_smul,sub_eq_add_neg]
def T2(k:ℕ)(a:XYZ k):XYZ k:=curl k (curl k a)
def T3(k:ℕ)(a:XYZ k):XYZ k:=curl k (T2 k a)
def characteristic(k:ℕ)(c:ℂ)(a:XYZ k):XYZ k:=
 T3 k a+(2:ℂ) • T2 k a+(1-c) • curl k a-c • a
theorem true_characteristic(k:ℕ)(c:ℂ)(a:XYZ k)(h:vecC k a=c • a):
 characteristic k c a=0:=by
 have H:=curl_square_identity k a
 change T2 k a+curl k a=vecC k a-gGrad k (gDiv k a) at H
 rw [h] at H
 have H2:=congrArg (curl k) H
 rw [curl_add,curl_sub,curl_smul,curl_gradient] at H2
 change T3 k a+T2 k a=c • curl k a- -gGrad k (gDiv k a) at H2
 calc
  _=(T3 k a+T2 k a)+(T2 k a+curl k a)-c • curl k a-c • a:=by unfold characteristic;module
  _=0:=by rw [H2,H];abel
def numerator(k:ℕ)(u v:ℂ)(a:XYZ k):XYZ k:=
 T2 k a-(u+v) • curl k a+(u*v) • a
lemma num_char(k:ℕ)(r u v:ℂ)(a:XYZ k):
 curl k (numerator k u v a)-r • numerator k u v a=
 T3 k a-(r+u+v) • T2 k a+(r*u+r*v+u*v) • curl k a-(r*u*v) • a:=by
 unfold numerator
 rw [curl_add,curl_sub,curl_smul,curl_smul]
 change T3 k a-(u+v) • T2 k a+(u*v) • curl k a-
  r • (T2 k a-(u+v) • curl k a+(u*v) • a)=_
 module
theorem numerator_eigen(k:ℕ)(c r u v:ℂ)(a:XYZ k)(h:vecC k a=c • a)
 (h₁:r+u+v= -2)(h₂:r*u+r*v+u*v=1-c)(h₃:r*u*v=c):
 curl k (numerator k u v a)=r • numerator k u v a:=by
 apply sub_eq_zero.mp
 rw [num_char,h₁,h₂,h₃,neg_smul,sub_neg_eq_add]
 exact true_characteristic k c a h
def projection(k:ℕ)(r u v:ℂ)(a:XYZ k):XYZ k:=
 ((r-u)*(r-v))⁻¹ • numerator k u v a
theorem actual_projection_eigen(k:ℕ)(c r u v:ℂ)(a:XYZ k)(h:vecC k a=c • a)
 (h₁:r+u+v= -2)(h₂:r*u+r*v+u*v=1-c)(h₃:r*u*v=c):
 curl k (projection k r u v a)=r • projection k r u v a:=by
 unfold projection
 rw [curl_smul,numerator_eigen k c r u v a h h₁ h₂ h₃,smul_smul,smul_smul]
 rw [mul_comm]
#print axioms true_characteristic
#print axioms numerator_eigen
#print axioms actual_projection_eigen
end AdS5CFT4.SUSY.PWMM
