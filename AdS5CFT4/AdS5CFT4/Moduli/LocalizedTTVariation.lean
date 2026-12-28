import AdS5CFT4.Moduli.LocalizedTTLinearJets
/-! Direct first variation of the exact radial Ricci from the three
exponential warps. Its equality to half the independently contracted
Einstein TT operator is established with every constraint error shown,
not by assuming the familiar Lichnerowicz identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Real

structure BackgroundJet where
  u:ℝ
  f:ℝ
  fp:ℝ
  fpp:ℝ
structure PerturbationJet where
  A:ℝ
  B:ℝ
  C:ℝ
  Ap:ℝ
  Bp:ℝ
  Cp:ℝ
  App:ℝ
  Bpp:ℝ
  Cpp:ℝ

def a0(g:BackgroundJet):ℝ:=baseSlope g.f g.fp
def a1(g:BackgroundJet):ℝ:=baseSlopeD g.f g.fp g.fpp
def c0(g:BackgroundJet):ℝ:=1/g.u
def c1(g:BackgroundJet):ℝ:= -1/g.u^2
def P0(g:BackgroundJet):ℝ:=a1 g+3*c1 g+(a0 g)^2+3*(c0 g)^2+a0 g*(a0 g+3*c0 g)
def P1(g:BackgroundJet)(h:PerturbationJet):ℝ:=
  h.App/2+3*h.Cpp/2+a0 g*h.Ap+3*c0 g*h.Cp-
    h.Bp/2*(a0 g+3*c0 g)+a0 g*(h.Ap/2+3*h.Cp/2)
def Pε(g:BackgroundJet)(h:PerturbationJet)(e:ℝ):ℝ:=
  (a1 g+e*h.App/2)+3*(c1 g+e*h.Cpp/2)+(a0 g+e*h.Ap/2)^2+
    3*(c0 g+e*h.Cp/2)^2-(-a0 g+e*h.Bp/2)*((a0 g+e*h.Ap/2)+3*(c0 g+e*h.Cp/2))

theorem Pε_zero(g:BackgroundJet)(h:PerturbationJet):Pε g h 0=P0 g:=by
  unfold Pε P0;ring
theorem Pε_jet(g:BackgroundJet)(h:PerturbationJet):HasDerivAt (Pε g h) (P1 g h) 0:=by
  have d(c v:ℝ):HasDerivAt (fun e:ℝ=>c+e*v/2) (v/2) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const v).div_const 2).const_add c
  have j:=(((((d (a1 g) h.App).add ((d (c1 g) h.Cpp).const_mul 3)).add
      ((d (a0 g) h.Ap).pow 2)).add ((d (c0 g) h.Cp).pow 2 |>.const_mul 3)).sub
      ((d (-a0 g) h.Bp).mul ((d (a0 g) h.Ap).add ((d (c0 g) h.Cp).const_mul 3))))
  apply j.congr_deriv
  simp [P1,Pi.add_apply,Pi.mul_apply,Pi.pow_apply] <;>ring

def deformedExterior(g:BackgroundJet)(h:PerturbationJet)(e:ℝ):ℝ:=
  warpRadialExpression (-log g.f/2+e*h.B/2) (a0 g+e*h.Ap/2)
    (-a0 g+e*h.Bp/2) (c0 g+e*h.Cp/2) (a1 g+e*h.App/2) (c1 g+e*h.Cpp/2)
theorem exterior_factor {g:BackgroundJet}(fp:0<g.f)(h:PerturbationJet)(e:ℝ):
    deformedExterior g h e= -g.f*exp (-e*h.B)*Pε g h e:=by
  unfold deformedExterior warpRadialExpression Pε
  have e1:(exp (2*(-log g.f/2+e*h.B/2)))⁻¹=g.f*exp (-e*h.B):=by
    rw [←exp_neg,show -(2*(-log g.f/2+e*h.B/2))=log g.f+(-e*h.B) by ring,
      exp_add,exp_log fp]
  rw [e1]
  ring
def directVariation(g:BackgroundJet)(h:PerturbationJet):ℝ:=
  g.f*h.B*P0 g-g.f*P1 g h
theorem actual_exterior_variation {g:BackgroundJet}(fp:0<g.f)(h:PerturbationJet):
    HasDerivAt (deformedExterior g h) (directVariation g h) 0:=by
  have eq:deformedExterior g h=(fun e=> -g.f*exp (-e*h.B)*Pε g h e):=
    funext (exterior_factor fp h)
  rw [eq]
  have d:=((((((hasDerivAt_id (0:ℝ)).neg.mul_const h.B).exp).const_mul (-g.f)).mul (Pε_jet g h)))
  apply d.congr_deriv
  simp [directVariation,Pε_zero] <;>ring

def traceD(h:PerturbationJet):ℝ:=h.Ap+h.Bp+3*h.Cp
def traceDD(h:PerturbationJet):ℝ:=h.App+h.Bpp+3*h.Cpp
def divValue(g:BackgroundJet)(h:PerturbationJet):ℝ:=
  h.Bp+a0 g*(h.B-h.A)+3*c0 g*(h.B-h.C)
def divD(g:BackgroundJet)(h:PerturbationJet):ℝ:=
  h.Bpp+a1 g*(h.B-h.A)+a0 g*(h.Bp-h.Ap)+
    3*c1 g*(h.B-h.C)+3*c0 g*(h.Bp-h.Cp)
def independentlyContracted(g:BackgroundJet)(h:PerturbationJet):ℝ:=
  -g.f*h.Bpp-(g.fp+3*g.f/g.u)*h.Bp+g.fp^2/(2*g.f)*(h.B-h.A)+
    6*g.f/g.u^2*(h.B-h.C)+g.fpp*h.A+3*g.fp/g.u*h.C

/-- Exact off-constraint relation, derived by two genuinely independent
geometric expressions. This also displays why a local value of TT alone
is insufficient: its first and second derivative constraints matter. -/
theorem independent_variation_identity {g:BackgroundJet}(up:0<g.u)(fp:0<g.f)
    (h:PerturbationJet):
    2*directVariation g h-independentlyContracted g h=
      -g.f*traceDD h+2*g.f*divD g h+g.fp*divValue g h-g.fp/2*traceD h:=by
  unfold directVariation independentlyContracted P0 P1 traceD traceDD divD divValue
    a0 a1 c0 c1 baseSlope baseSlopeD
  field_simp [up.ne',fp.ne']
  ring

theorem on_TT_jets {g:BackgroundJet}(up:0<g.u)(fp:0<g.f)(h:PerturbationJet)
    (t1:traceD h=0)(t2:traceDD h=0)(v0:divValue g h=0)(v1:divD g h=0):
    2*directVariation g h=independentlyContracted g h:=by
  have e:=independent_variation_identity up fp h
  rw [t1,t2,v0,v1] at e
  linarith
#print axioms actual_exterior_variation
#print axioms independent_variation_identity
#print axioms on_TT_jets
end AdS5CFT4.Moduli.Localized.GL
