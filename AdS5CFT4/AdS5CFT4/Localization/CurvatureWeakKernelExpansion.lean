import AdS5CFT4.Localization.CurvatureWeakJetAnalysis
import AdS5CFT4.Localization.CurvatureTiltKernelSum
import AdS5CFT4.Localization.CurvatureGammaPhaseBinding
/-! Physical Zhukovsky difference is the real difference of
two circle cosines. The true rational and Gamma kernels
therefore have actual continuous normalized second-order jets
on every compact weak-coupling domain. -/
noncomputable section
open Complex Real Set Filter
namespace AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (w w_real gammaKernel)
open AdS5CFT4.Localization.CurvatureTiltKernel (rationalKernel restSum constant actual_rest_cont)
open AdS5CFT4.Localization.CurvatureGammaPhase (regular regular_cont regular_zero gammaKernel_exact)
open AdS5CFT4.Localization.CurvatureNotebook (sine2 cosine3 zeta3)

def uPoint(p:Point):ℝ:=2*Real.cos (2*π*p.1)-2*Real.cos (2*π*p.2)
def uC(p:Point):ℂ:=(uPoint p:ℂ)
lemma uPoint_cont:Continuous uPoint:=by unfold uPoint;fun_prop
lemma uC_cont:Continuous uC:=Complex.continuous_ofReal.comp uPoint_cont
lemma uC_actual(p:Point):uC p=w p.1-w p.2:=by
  unfold uC uPoint
  rw [w_real,w_real]
  push_cast
  ring

def tiltK(φ g:ℝ)(p:Point):ℂ:=rationalKernel φ (g*uPoint p)
def tiltMinusK(φ g:ℝ)(p:Point):ℂ:=rationalKernel φ (-g*uPoint p)
def gammaK(g:ℝ)(p:Point):ℂ:=gammaKernel (g*uPoint p)
def ca(φ:ℝ):ℂ:=2*I*(sine2 φ:ℂ)
def cb(φ:ℝ):ℂ:=2*I*(cosine3 φ:ℂ)

def tiltExpansion(r φ:ℝ):Expansion r (tiltK φ)
    (fun _=>constant φ) (fun p=>ca φ*uC p) (fun p=>cb φ*(uC p)^2) where
  rem:=fun g p=>(g:ℂ)*(uC p)^3*restSum φ (g*uPoint p)
  identity:=by intro g G p;unfold tiltK rationalKernel ca cb uC;push_cast;ring
  a_cont:=continuous_const
  b_cont:=uC_cont.const_mul _
  c_cont:=(uC_cont.pow 2).const_mul _
  rem_cont:=by
    have G:Continuous (fun p:T=>(p.1:ℂ)):=Complex.continuous_ofReal.comp continuous_fst
    have U:=uC_cont.comp (continuous_snd:Continuous (Prod.snd:T→Point))
    have P:Continuous (fun p:T=>(φ,p.1*uPoint p.2)):=continuous_const.prodMk
      (continuous_fst.mul (uPoint_cont.comp continuous_snd))
    exact ((G.mul (U.pow 3)).mul (actual_rest_cont.comp P)).continuousOn
  rem_zero:=by intro p;simp

def tiltMinusExpansion(r φ:ℝ):Expansion r (tiltMinusK φ)
    (fun _=>constant φ) (fun p=>-ca φ*uC p) (fun p=>cb φ*(uC p)^2) where
  rem:=fun g p=>-(g:ℂ)*(uC p)^3*restSum φ (-g*uPoint p)
  identity:=by intro g G p;unfold tiltMinusK rationalKernel ca cb uC;push_cast;ring
  a_cont:=continuous_const
  b_cont:=uC_cont.const_mul _
  c_cont:=(uC_cont.pow 2).const_mul _
  rem_cont:=by
    have G:Continuous (fun p:T=>-(p.1:ℂ)):=(Complex.continuous_ofReal.comp continuous_fst).neg
    have U:=uC_cont.comp (continuous_snd:Continuous (Prod.snd:T→Point))
    have P:Continuous (fun p:T=>(φ,-p.1*uPoint p.2)):=continuous_const.prodMk
      (continuous_fst.neg.mul (uPoint_cont.comp continuous_snd))
    exact ((G.mul (U.pow 3)).mul (actual_rest_cont.comp P)).continuousOn
  rem_zero:=by intro p;simp

def gammaConstant:ℂ:= -2*I*(Real.eulerMascheroniConstant:ℂ)
def gammaSecond:ℂ:=2*I*(zeta3:ℂ)

def gammaExpansion(r:ℝ):Expansion r gammaK
    (fun _=>gammaConstant) (fun p=>0*uC p) (fun p=>gammaSecond*(uC p)^2) where
  rem:=fun g p=>2*I*(uC p)^2*((regular (g*uPoint p)-zeta3:ℝ):ℂ)
  identity:=by intro g G p;unfold gammaK;rw [gammaKernel_exact];unfold gammaConstant gammaSecond uC;push_cast;ring
  a_cont:=continuous_const
  b_cont:=uC_cont.const_mul 0
  c_cont:=(uC_cont.pow 2).const_mul _
  rem_cont:=by
    have U:=uC_cont.comp (continuous_snd:Continuous (Prod.snd:T→Point))
    have P:Continuous (fun p:T=>p.1*uPoint p.2):=continuous_fst.mul (uPoint_cont.comp continuous_snd)
    have Q:Continuous (fun p:T=>((regular (p.1*uPoint p.2)-zeta3:ℝ):ℂ)):=
      Complex.continuous_ofReal.comp ((regular_cont.comp P).sub continuous_const)
    exact (((U.pow 2).const_mul (2*I)).mul Q).continuousOn
  rem_zero:=by intro p;simp [regular_zero,zeta3,AdS5CFT4.Localization.CurvatureGammaPhase.p]

#print axioms tiltExpansion
#print axioms gammaExpansion
end AdS5CFT4.Localization.CurvatureWeakJet
