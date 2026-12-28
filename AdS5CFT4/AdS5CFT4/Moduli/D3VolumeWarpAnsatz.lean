import AdS5CFT4.Moduli.D3VolumeWarpFlux
/-! Specialize the verified ten-dimensional geometry to the
five-dimensional Einstein-frame S⁵ breathing ansatz:
g10=e^(−10U/3)(dr²+e^(2A)η₄)+L² e^(2U)dΩ₅².
All coordinate derivatives and mixed Ricci entries come from the
nonlinear metric, not a linearized mass matrix. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Localized Ix Real

def outerWarp(A U:ℝ→ℝ)(r:ℝ):ℝ:=A r-5*U r/3
def baseWarp(U:ℝ→ℝ)(r:ℝ):ℝ:= -5*U r/3
def innerWarp(L:ℝ)(U:ℝ→ℝ)(r:ℝ):ℝ:=log L+U r
theorem outerWarp_jet {A U:ℝ→ℝ}{r a u:ℝ}(dA:HasDerivAt A a r)(dU:HasDerivAt U u r):
    HasDerivAt (outerWarp A U) (a-5*u/3) r:=
  dA.sub ((dU.const_mul 5).div_const 3)
theorem baseWarp_jet {U:ℝ→ℝ}{r u:ℝ}(dU:HasDerivAt U u r):
    HasDerivAt (baseWarp U) (-5*u/3) r:=by
  convert ((dU.const_mul (-5)).div_const 3) using 1
  · funext t;unfold baseWarp;ring
theorem innerWarp_jet(L:ℝ){U:ℝ→ℝ}{r u:ℝ}(dU:HasDerivAt U u r):
    HasDerivAt (innerWarp L U) u r:=dU.const_add (log L)
theorem E_base(U:ℝ):E (-5*U/3)=exp (-10*U/3):=by unfold E;ring_nf
theorem Ebase_inv(U:ℝ):(E (-5*U/3))⁻¹=exp (10*U/3):=by
  rw [E_base,←exp_neg];ring_nf
theorem E_inner {L:ℝ}(lp:0<L)(U:ℝ):E (log L+U)=L^2*exp (2*U):=by
  unfold E
  rw [show 2*(log L+U)=2*log L+2*U by ring,exp_add,
    show exp (2*log L)=(exp (log L))^2 by simpa using exp_natCast_mul 2 (log L),exp_log lp]

def scalarBox(a u upp:ℝ):ℝ:=upp+4*a*u
def scaledRR(a u app upp:ℝ):ℝ:= -4*(app+a^2)+5/3*scalarBox a u upp-40/3*u^2
def scaledXX(a u app upp:ℝ):ℝ:= -(app+4*a^2)+5/3*scalarBox a u upp
def curvedS(L U:ℝ):ℝ:=4/L^2*exp (-16*U/3)
def scaledSS(L U a u upp:ℝ):ℝ:=curvedS L U-scalarBox a u upp
def scaledRicci(L U a u app upp:ℝ):Ix→Ix→ℝ
  | r,r=>scaledRR a u app upp
  | x i,x j=>δ i j*scaledXX a u app upp
  | s i,s j=>δ i j*scaledSS L U a u upp
  | _,_=>0
theorem warped_mixed_components {L:ℝ}(lp:0<L)(U a u app upp:ℝ)(i j:Ix):
    mixedComponents (-5*U/3) (log L+U) (a-5*u/3) (-5*u/3) u (app-5*upp/3) upp i j=
      exp (10*U/3)*scaledRicci L U a u app upp i j:=by
  have q:4/E (log L+U)=exp (10*U/3)*curvedS L U:=by
    rw [E_inner lp]
    unfold curvedS
    have h:exp (10*U/3)*exp (-16*U/3)=exp (-2*U):=by rw [←exp_add];ring_nf
    calc 4/(L^2*exp (2*U)) = 4/L^2*exp (-2*U):=by rw [div_eq_mul_inv,mul_inv_rev,←exp_neg];ring
      _=_:=by rw [←h];ring
  have eval(z:ℝ):z/E (-5*U/3)=z*exp (10*U/3):=by rw [div_eq_mul_inv,Ebase_inv]
  cases i<;>cases j<;>simp only [mixedComponents,scaledRicci,scaledRR,scaledXX,scaledSS,rrTerm,xxTerm,ssTerm,
    scalarBox,eval,q]
  all_goals ring
def breathingRicci(L:ℝ)(A U:ℝ→ℝ)(r:ℝ)(i j:Ix):ℝ:=
  ricciMixed (outerWarp A U) (baseWarp U) (innerWarp L U) r i j
theorem actual_breathing_Ricci {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U Ap Up:ℝ→ℝ}{app upp:ℝ}
    (dA:∀r>R,HasDerivAt A (Ap r) r)(dU:∀r>R,HasDerivAt U (Up r) r)
    (ddA:HasDerivAt Ap app t)(ddU:HasDerivAt Up upp t)(i j:Ix):
    breathingRicci L A U t i j=
      exp (10*U t/3)*scaledRicci L (U t) (Ap t) (Up t) app upp i j:=by
  have jA(r:ℝ)(hr:R<r):HasDerivAt (outerWarp A U) (outerWarp Ap Up r) r:=
    outerWarp_jet (dA r hr) (dU r hr)
  have jB(r:ℝ)(hr:R<r):HasDerivAt (baseWarp U) (baseWarp Up r) r:=
    baseWarp_jet (dU r hr)
  have jC(r:ℝ)(hr:R<r):HasDerivAt (innerWarp L U) (Up r) r:=
    innerWarp_jet L (dU r hr)
  unfold breathingRicci
  rw [actual_mixed_Ricci ht jA jB jC (outerWarp_jet ddA ddU) (baseWarp_jet ddU) ddU]
  exact warped_mixed_components lp _ _ _ _ _ _ _

def fluxScaled(L U:ℝ):ℝ:=4/L^2*exp (-40*U/3)
def scaledSource(L U:ℝ)(i:Ix):ℝ:=match i with
  | r|x _=> -fluxScaled L U
  | s _=>fluxScaled L U
theorem source_factor(L U:ℝ)(i:Ix):source L U i=exp (10*U/3)*scaledSource L U i:=by
  have e:exp (10*U/3)*exp (-40*U/3)=exp (-10*U):=by rw [←exp_add];ring_nf
  have h:4/L^2*exp (-10*U)=exp (10*U/3)*(4/L^2*exp (-40*U/3)):=by
    rw [←e];ring
  have hneg: -4/L^2*exp (-10*U)=exp (10*U/3)* -(4/L^2*exp (-40*U/3)):=by
    calc _= -(4/L^2*exp (-10*U)):=by ring
      _=_:=by rw [h];ring
  cases i<;>simp only [source,scaledSource,fluxScaled]
  · exact hneg
  · exact hneg
  · exact h

#print axioms actual_breathing_Ricci
#print axioms source_factor
end AdS5CFT4.Moduli.VolumeWarp
