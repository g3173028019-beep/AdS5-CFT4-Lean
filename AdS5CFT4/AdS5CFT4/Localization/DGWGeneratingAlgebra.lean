import Mathlib
/-! # Cleared polynomial identity of the all-rank DGW generating equation
Source Dorigoni--Green--Wen--Xie arXiv:2210.14038 Eq.2.2,2.5.
Use exactly its generating numerator and two denominators A,D.
The (3/2) overall constant is restored in the positive analytic
weight. There is no assumed differential equation: the identity
below is verified by polynomial ring normalization for all t,z.
-/
noncomputable section
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra
def A(z:ℝ):ℝ:=1-z
def D(t z:ℝ):ℝ:=(t+1)^2-(t-1)^2*z
def Dt(t z:ℝ):ℝ:=2*(t+1)-2*(t-1)*z
def Dtt(z:ℝ):ℝ:=2*(1-z)
def Dz(t:ℝ):ℝ:=-(t-1)^2

def a(t:ℝ):ℝ:=3*t^5-4*t^4-14*t^3-4*t^2+3*t
def b(t:ℝ):ℝ:=3*t^5+4*t^4-14*t^3+4*t^2+3*t
def a1(t:ℝ):ℝ:=15*t^4-16*t^3-42*t^2-8*t+3
def b1(t:ℝ):ℝ:=15*t^4+16*t^3-42*t^2+8*t+3
def a2(t:ℝ):ℝ:=60*t^3-48*t^2-84*t-8
def b2(t:ℝ):ℝ:=60*t^3+48*t^2-84*t+8
def P(t z:ℝ):ℝ:=z^2*a t-z^3*b t
def Pt(t z:ℝ):ℝ:=z^2*a1 t-z^3*b1 t
def Ptt(t z:ℝ):ℝ:=z^2*a2 t-z^3*b2 t
def Pz(t z:ℝ):ℝ:=2*z*a t-3*z^2*b t
def Pzz(t z:ℝ):ℝ:=2*a t-6*z*b t
theorem original_P(t z:ℝ):P t z=t*z^2*((t-3)*(3*t-1)*(t+1)^2-z*(t+3)*(3*t+1)*(t-1)^2):=by
  unfold P a b;ring

def Nt(t z:ℝ):ℝ:=2*D t z*Pt t z-7*Dt t z*P t z
def Ntt(t z:ℝ):ℝ:=4*(D t z)^2*Ptt t z-28*D t z*Dt t z*Pt t z+
  (63*(Dt t z)^2-14*D t z*Dtt z)*P t z
def Nz(t z:ℝ):ℝ:=2*A z*D t z*Pz t z+(3*D t z-7*A z*Dz t)*P t z
def Nzz(t z:ℝ):ℝ:=4*(A z)^2*(D t z)^2*Pzz t z+
  4*A z*D t z*(3*D t z-7*A z*Dz t)*Pz t z+
  (15*(D t z)^2-42*A z*D t z*Dz t+63*(A z)^2*(Dz t)^2)*P t z

theorem cleared_equation(t z:ℝ):
    z*(t^2*Ntt t z+4*t*D t z*Nt t z)=
      8*(D t z)^2*(1+z+z^2)*P t z-4*z*(2*z+1)*D t z*Nz t z+z^2*Nzz t z:=by
  unfold Nt Ntt Nz Nzz P Pt Ptt Pz Pzz A D Dt Dtt Dz a b a1 b1 a2 b2
  ring
#print axioms original_P
#print axioms cleared_equation
end AdS5CFT4.Localization.DGWGeneratingAlgebra
