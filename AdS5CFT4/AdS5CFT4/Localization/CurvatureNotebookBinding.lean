import AdS5CFT4.Localization.CurvatureNotebookJet
/-! Independent source reconstruction from the authors' ancillary
NearBPSWeakCoupling.nb, not a fit to the weak-coupling answer.
The notebook defines iθ_n=Iθ_n/g^|n|, and its nine TS terms are
explicitly normalized using iθ_1 and iθ_2. The displayed paper
3.80 instead has capitals Iθ in those denominator factors.
The TS operator contributes the original two contour measures
and −1/2 from its inner Γ operator. Here we keep that final −1/2
outside and bind every numerator/denominator before expanding. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureContour

def nbA(g a x y sx sy E1 E2 kplus k0:ℂ):ℂ:=
  -2*I*x*y*(sy^2*E1+sx*sy*E2)*kplus/(g^4*a^2)
  +2*I*x*y*sx*sy*k0/(g^4*a^2)

def nbR(g a x y U V sy E1 kp k0:ℂ):ℂ:=
  2*I*U*V*(y*sy/(y^2-1)+x*sy/(x^2-1))*E1*kp/(g^3*a)
  -4*I*x^2*V*sy*k0/((x^2-1)*g^2*a)
def nbB(g a b x U V sx sy E1 Em kp km k0:ℂ):ℂ:=
  I*b*U*V*x*(sy^2*E1*kp+sx^2*Em*km-2*sx*sy*k0)/
    (g^3*a^3*(x^2-1))

def notebookSource(g a b x y U V sx sy E1 E2 Em kp km k0:ℂ):ℂ:=
  nbA g a U V sx sy E1 E2 kp k0+
  nbR g a x y U V sy E1 kp k0+nbB g a b x U V sx sy E1 Em kp km k0

def reducedA(U V jx jy rx ry E1 E2 kp k0:ℂ):ℂ:=
  -2*U*V*jx*jy*(ry^2*E1+rx*ry*E2)*kp+2*U*V*jx*jy*rx*ry*k0
def reducedR(x U V jx jy ry E1 kp k0:ℂ):ℂ:=
  2*U*V*(jx+jy)*ry*E1*kp-4*x*V*jy*ry*k0
def reducedB(U V jy rx ry ρ E1 Em kp km k0:ℂ):ℂ:=
  U*V*jy*ρ*(ry^2*E1*kp+rx^2*Em*km-2*rx*ry*k0)

theorem exact_source_scale(g a b x y U V rx ry E1 E2 Em kp km k0:ℂ)
    (G:g≠0)(A:a≠0)(X:x≠0)(Y:y≠0)(XP:x^2-1≠0)(YP:y^2-1≠0):
    (g*(x-x⁻¹))*(g*(y-y⁻¹))*
      notebookSource g a b x y (g*U) (g*V) (g*a*rx) (g*a*ry) E1 E2 Em kp km k0
      = I*g^2*(reducedA U V (x-x⁻¹) (y-y⁻¹) rx ry E1 E2 kp k0+
        reducedR x U V (x-x⁻¹) (y-y⁻¹) ry E1 kp k0+
        reducedB U V (y-y⁻¹) rx ry (g*b/a) E1 Em kp km k0):=by
  unfold notebookSource nbA nbR nbB reducedA reducedR reducedB
  field_simp [G,A,X,Y,XP,YP]

-- Bind the actual tilted-kernel exponential to the exact Laurent
-- exponent in each source term, not a guessed phase convention.
theorem phase_bind(g φ x y:ℂ):
    exp (2*g*φ*((y-y⁻¹)-(x-x⁻¹)))*exp (2*φ*(g*(x+x⁻¹)-g*(y+y⁻¹)))=
      exp (4*g*φ*(x⁻¹-y⁻¹)):=by
  rw [←Complex.exp_add]
  congr 1
  ring
theorem phase_bind_second(g φ x y:ℂ):
    exp (2*g*φ*((x-x⁻¹)+(y-y⁻¹)))*exp (2*φ*(g*(x+x⁻¹)-g*(y+y⁻¹)))=
      exp (4*g*φ*(x-y⁻¹)):=by
  rw [←Complex.exp_add]
  congr 1
  ring
theorem phase_bind_minus(g φ x y:ℂ):
    exp (2*g*φ*((x-x⁻¹)-(y-y⁻¹)))*exp (-2*φ*(g*(x+x⁻¹)-g*(y+y⁻¹)))=
      exp (4*g*φ*(y⁻¹-x⁻¹)):=by
  rw [←Complex.exp_add]
  congr 1
  ring

#print axioms exact_source_scale
#print axioms phase_bind
end AdS5CFT4.Localization.CurvatureNotebook
