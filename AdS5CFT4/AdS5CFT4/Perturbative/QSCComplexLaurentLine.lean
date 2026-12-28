import AdS5CFT4.Perturbative.QSCParamPolySeeds
import AdS5CFT4.Perturbative.QSCAnalyticParameterUpper

/-! A complex affine line in the actual analytic
Konishi P source: the leading amplitudes and physical
charges are fixed, and the perturbation has zero
constant Laurent coefficient. On every compact
parameter disk this is a literal analytic trial family. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Polynomial Set Metric
open AdS5CFT4.Perturbative.QSC.ShortCut (exterior)

structure LaurentLine where
  g:ℝ
  gPos:0<g
  d:ℝ
  dLow:4<d
  dHigh:d<5
  radius:ℝ
  radiusOne:1<radius
  f0:Fin 4→ℂ→ℂ
  f1:Fin 4→ℂ→ℂ
  cont0:∀a,ContinuousOn (f0 a) (closedBall 0 radius)
  cont1:∀a,ContinuousOn (f1 a) (closedBall 0 radius)
  analytic0:∀a w,‖w‖<radius→AnalyticAt ℂ (f0 a) w
  analytic1:∀a w,‖w‖<radius→AnalyticAt ℂ (f1 a) w
  leading0:∀a,(g:ℂ)^(kinMInt a)*f0 a 0=kinInputA d a
  leading1:∀a,f1 a 0=0

def LaurentLine.f (T:LaurentLine)(u:ℂ)(a:Fin 4)(w:ℂ):ℂ:=T.f0 a w+u*T.f1 a w

def LaurentLine.p (T:LaurentLine)(u:ℂ):ℂ→Vec4:=reducedLaurentP T.g (T.f u)
def LaurentLine.r (T:LaurentLine)(u:ℂ)(w:ℂ):Vec4:=chiAction (T.p u w)
def LaurentLine.P (T:LaurentLine)(u:ℂ):ℂ→Vec4:=laurentP T.g (T.f u)
def LaurentLine.R (T:LaurentLine)(u:ℂ)(w:ℂ):Vec4:=chiAction (T.P u w)

theorem LaurentLine.analytic (T:LaurentLine)(u:ℂ)(a:Fin 4)(w:ℂ)(W:‖w‖<T.radius):
    AnalyticAt ℂ (T.f u a) w:=(T.analytic0 a w W).add (analyticAt_const.mul (T.analytic1 a w W))

theorem LaurentLine.leading(T:LaurentLine)(u:ℂ)(a:Fin 4):
    (T.g:ℂ)^(kinMInt a)*T.f u a 0=kinInputA T.d a:=by
  unfold LaurentLine.f
  rw [T.leading1,mul_zero,add_zero,T.leading0]

theorem LaurentLine.pLeading(T:LaurentLine)(u:ℂ):T.p u 0=kinInputA T.d:=by
  funext a
  rw [LaurentLine.p,reducedLaurentP_leading]
  exact T.leading u a

theorem LaurentLine.pEven(T:LaurentLine)(u:ℂ):EvenAnalytic (T.p u):=
  reducedLaurentP_even_analytic T.g T.gPos _ (fun a w W=>T.analytic u a w (W.trans T.radiusOne))

theorem LaurentLine.rEven(T:LaurentLine)(u:ℂ):EvenAnalytic (T.r u):=
  chiAction_even_analytic _ (T.pEven u)

theorem LaurentLine.fPoly(T:LaurentLine)(a:Fin 4):ParamPolynomial (fun u w=>T.f u a w):=by
  change ParamPolynomial (fun u w=>T.f0 a w+u*T.f1 a w)
  have X0:ParamPolynomial (fun u _=>u):=by simpa using paramPoly_unary (X:Polynomial ℂ)
  exact paramPoly_add (paramPoly_const (T.f0 a)) (paramPoly_mul X0 (paramPoly_const (T.f1 a)))

theorem LaurentLine.pPoly(T:LaurentLine)(a:Fin 4):ParamPolynomial (fun u w=>T.p u w a):=
  paramPoly_mul (paramPoly_const (fun w=>(infinityScale T.g w)^(kinM a)))
    (paramPoly_comp_right (T.fPoly a) (fun w=>(w*infinityScale T.g w)^2))

theorem chi_paramPoly (p:ℂ→ℂ→Vec4)(P:∀a,ParamPolynomial (fun u w=>p u w a))(a:Fin 4):
    ParamPolynomial (fun u w=>chiAction (p u w) a):=by
  fin_cases a
  · have H:=paramPoly_sub (paramPoly_const (fun _=>0)) (P 3)
    change ParamPolynomial (fun u w=>-p u w 3)
    simpa only [zero_sub] using H
  · exact P 2
  · have H:=paramPoly_sub (paramPoly_const (fun _=>0)) (P 1)
    change ParamPolynomial (fun u w=>-p u w 1)
    simpa only [zero_sub] using H
  · exact P 0

theorem LaurentLine.rPoly(T:LaurentLine)(a:Fin 4):ParamPolynomial (fun u w=>T.r u w a):=
  chi_paramPoly T.p T.pPoly a

theorem LaurentLine.PPoly(T:LaurentLine)(a:Fin 4):ParamPolynomial (fun u w=>T.P u w a):=
  paramPoly_mul (paramPoly_const (fun w=>(exterior T.g w)⁻¹^(kinMInt a)))
    (paramPoly_comp_right (T.fPoly a) (fun w=>((exterior T.g w)⁻¹)^2))

theorem LaurentLine.RPoly(T:LaurentLine)(a:Fin 4):ParamPolynomial (fun u w=>T.R u w a):=
  chi_paramPoly T.P T.PPoly a

def LaurentLine.family(T:LaurentLine)(b:ℝ):
    AnalyticTrialFamily (closedBall (0:ℂ) b) where
  g:=fun _=>T.g
  d:=fun _=>T.d
  gCont:=continuous_const
  dCont:=continuous_const
  gPos:=fun _=>T.gPos
  dLow:=fun _=>T.dLow
  dHigh:=fun _=>T.dHigh
  radius:=T.radius
  radiusOne:=T.radiusOne
  f:=fun u=>T.f u
  fCont:=by
    intro a
    have F(i:Fin 2):ContinuousOn (fun q:(closedBall (0:ℂ) b) × ℂ=>
        (if i=0 then T.f0 a else T.f1 a) q.2) (paramDisk _ T.radius):=by
      fin_cases i
      · exact (T.cont0 a).comp continuous_snd.continuousOn (fun q Q=>Q.2)
      · exact (T.cont1 a).comp continuous_snd.continuousOn (fun q Q=>Q.2)
    exact (F 0).add ((continuous_subtype_val.comp continuous_fst).continuousOn.mul (F 1))
  fAnalytic:=fun x a w W=>T.analytic x a w W
  fLeading:=fun x a=>T.leading x a

#print axioms LaurentLine.family
#print axioms LaurentLine.pPoly
#print axioms LaurentLine.PPoly
end AdS5CFT4.Perturbative.QSC.MixedQ
