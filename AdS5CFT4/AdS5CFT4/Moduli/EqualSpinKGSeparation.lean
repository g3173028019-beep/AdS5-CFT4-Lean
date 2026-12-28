import AdS5CFT4.Moduli.EqualSpinKGRadial
/-! Explicit bridge from actual measured metric and actual selected
S3 angular eigen-polynomial to the scalar radial equation. No
division by an angular value (which can have nodes). -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open GlobalKG.Angular Complex MvPolynomial Finset
open scoped BigOperators

theorem full_angular_potential {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (ω q m:ℝ)(l:ℕ)(p:Harmonic l)(s:V)(hs:dot s s=1)
    (eig:chargeOp p.val.val=C (q:ℂ)*p.val.val):
    ((-L^2*(∑i:Fin 5,∑j:Fin 5,phaseCovector L ω q i*inverseMatrix L u w x i j*
        phaseCovector L ω q j):ℝ):ℂ)*evalReal p.val.val s+
      horizontalLB p.val.val s/(x:ℂ)-(m:ℂ)*evalReal p.val.val s=
        (potential u w x ω q m l:ℂ)*evalReal p.val.val s:=by
  rw [actual_horizontal_eigen l p s hs q eig,←actual_KG_potential lp up d hx]
  unfold actualPotential
  push_cast
  ring

theorem actual_selected_separation {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (ω q m:ℝ)(l:ℕ)(p:Harmonic l)(s:V)(hs:dot s s=1)
    (eig:chargeOp p.val.val=C (q:ℂ)*p.val.val)
    (R:ℝ→ℂ)(Jp:ℂ)(hJ:HasDerivAt (weightedFlux u w R) Jp x):
    ((L^2/volumeDensity L x:ℝ)*deriv (actualWeightedFlux L u w R) x)*evalReal p.val.val s+
    (((-L^2*(∑i:Fin 5,∑j:Fin 5,phaseCovector L ω q i*inverseMatrix L u w x i j*
        phaseCovector L ω q j):ℝ):ℂ)*evalReal p.val.val s+
      horizontalLB p.val.val s/(x:ℂ)-(m:ℂ)*evalReal p.val.val s)*R x=
      radialKG u w ω q m l R x*evalReal p.val.val s:=by
  rw [actual_radial_divergence lp up d hx R Jp hJ,full_angular_potential lp up d hx ω q m l p s hs eig]
  unfold radialKG
  rw [hJ.deriv]
  ring

#print axioms full_angular_potential
#print axioms actual_selected_separation
end AdS5CFT4.Moduli.EqualSpin
