import AdS5CFT4.Localization.CurvatureContourBessel
/-! Literal (A.9) of 2203.09556, with the single missing subscript
restored from 1510.02098 (D.4): sinh(2πu_x) in the fourth line.
The three groups collect regular terms and simple x²−1,y²−1 poles.
No choice of any additional kernel finite-part prescription is made. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureContour

def rawRegular(g x y U V B1 Hz Hy Sz Sy Tz Ty:ℂ):ℂ:=
  -8*I*Hz*U*V*x^2*Sy/B1^2
  +Sy^2*(32*I*x*y*U*V/B1^2)
  +Hy^2*(16*I*x*y*U*V/B1^2)
  +Hy*(-8*I*x*Hz*U*V*y/B1^2-8*I*U*V*Tz*y/(g*B1^2)
      -(32*I*x*y*U*V/B1^2)*Sy)
  +Sz*Sy*(16*I*U*V/B1^2-16*I*y^2*U*V/B1^2)
  +Sy*(8*I*x*U*V/B1-Tz*(16*I*U*V/(g*B1^2))+Ty*(16*I*x*U*V/(g*B1^2)))

def rawPoleX(g x y U V B1 B2 Hy Sz Sy Tz Ty:ℂ):ℂ:=
  Sy^2*(8*I*x*y*B2*U*V/(g*Real.pi*B1^3))
  +Hy^2*(4*I*x*y*B2*U*V/(g*Real.pi*B1^3))
  +Hy*(4*I*x*U*V*y^2/B1-(8*I*x*y*B2*U*V/(g*Real.pi*B1^3))*Sy)
  +Ty*(8*I*x*y*U*V/(g*B1))
  -Sz*(4*I*x*B2*U*V*Ty/(g^2*Real.pi*B1^3))
  +Sy*(8*I*x*U*V*y^2/B1-8*I*x*U*V/B1
      -Tz*(4*I*x*B2*U*V/(g^2*Real.pi*B1^3))
      +Ty*(4*I*x*B2*U*V/(g^2*Real.pi*B1^3)))

def rawPoleY(g x y U V B1 B2 Hy Sy Ty:ℂ):ℂ:=
  -Sy^2*(8*I*x*y*B2*U*V/(g*Real.pi*B1^3))
  -Hy*(16*I*x*U*V/B1)
  -Ty*(8*I*x*y*U*V/(g*B1))
  +Sy*(32*I*x*U*V/B1)

def rawF(g x y U V B1 B2 Hz Hy Sz Sy Tz Ty:ℂ):ℂ:=
  rawRegular g x y U V B1 Hz Hy Sz Sy Tz Ty+
  rawPoleX g x y U V B1 B2 Hy Sz Sy Tz Ty/(x^2-1)+
  rawPoleY g x y U V B1 B2 Hy Sy Ty/(y^2-1)

/- After extracting g², use the scaled variables
U=u_x/g, V=u_y/g, B1=I1/g, B2=I2/g²,
H=sinh/g, S=S0/g³, T=S1/g². These expressions remain regular
at g=0 independently of any contour Gamma kernel. -/
def normRegular(g x y U V B1 Hz Hy Sz Sy Tz Ty:ℂ):ℂ:=
  g^2*(-8*I*Hz*U*V*x^2*Sy/B1^2)
  +g^4*Sy^2*(32*I*x*y*U*V/B1^2)
  +Hy^2*(16*I*x*y*U*V/B1^2)
  +Hy*(-8*I*x*Hz*U*V*y/B1^2-8*I*U*V*Tz*y/B1^2
      -g^2*(32*I*x*y*U*V/B1^2)*Sy)
  +g^4*Sz*Sy*(16*I*U*V/B1^2-16*I*y^2*U*V/B1^2)
  +g^2*Sy*(8*I*x*U*V/B1-Tz*(16*I*U*V/B1^2)+Ty*(16*I*x*U*V/B1^2))

def normPoleX(g x y U V B1 B2 Hy Sz Sy Tz Ty:ℂ):ℂ:=
  g^4*Sy^2*(8*I*x*y*B2*U*V/(Real.pi*B1^3))
  +Hy^2*(4*I*x*y*B2*U*V/(Real.pi*B1^3))
  +Hy*(4*I*x*U*V*y^2/B1-g^2*(8*I*x*y*B2*U*V/(Real.pi*B1^3))*Sy)
  +Ty*(8*I*x*y*U*V/B1)
  -g^2*Sz*(4*I*x*B2*U*V*Ty/(Real.pi*B1^3))
  +g^2*Sy*(8*I*x*U*V*y^2/B1-8*I*x*U*V/B1
      -Tz*(4*I*x*B2*U*V/(Real.pi*B1^3))
      +Ty*(4*I*x*B2*U*V/(Real.pi*B1^3)))

def normPoleY(g x y U V B1 B2 Hy Sy Ty:ℂ):ℂ:=
  -g^4*Sy^2*(8*I*x*y*B2*U*V/(Real.pi*B1^3))
  -Hy*(16*I*x*U*V/B1)
  -Ty*(8*I*x*y*U*V/B1)
  +g^2*Sy*(32*I*x*U*V/B1)

theorem actual_regular_scale(g x y U V B1 Hz Hy Sz Sy Tz Ty:ℂ)(G:g≠0)(B:B1≠0):
    rawRegular g x y (g*U) (g*V) (g*B1) (g*Hz) (g*Hy) (g^3*Sz) (g^3*Sy) (g^2*Tz) (g^2*Ty)
      =g^2*normRegular g x y U V B1 Hz Hy Sz Sy Tz Ty:=by
  unfold rawRegular normRegular
  field_simp [G,B]
  <;>ring

theorem actual_poleX_scale(g x y U V B1 B2 Hy Sz Sy Tz Ty:ℂ)(G:g≠0)(B:B1≠0):
    rawPoleX g x y (g*U) (g*V) (g*B1) (g^2*B2) (g*Hy) (g^3*Sz) (g^3*Sy) (g^2*Tz) (g^2*Ty)
      =g^2*normPoleX g x y U V B1 B2 Hy Sz Sy Tz Ty:=by
  unfold rawPoleX normPoleX
  field_simp [G,B,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;>ring

theorem actual_poleY_scale(g x y U V B1 B2 Hy Sy Ty:ℂ)(G:g≠0)(B:B1≠0):
    rawPoleY g x y (g*U) (g*V) (g*B1) (g^2*B2) (g*Hy) (g^3*Sy) (g^2*Ty)
      =g^2*normPoleY g x y U V B1 B2 Hy Sy Ty:=by
  unfold rawPoleY normPoleY
  field_simp [G,B,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;>ring

#print axioms actual_regular_scale
#print axioms actual_poleX_scale
#print axioms actual_poleY_scale
end AdS5CFT4.Localization.CurvatureContour
