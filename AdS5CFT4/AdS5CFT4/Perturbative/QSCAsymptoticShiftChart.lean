import AdS5CFT4.Perturbative.QSCAsymptoticSymmetric
import AdS5CFT4.Perturbative.QSCShiftedComplexPower
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! On the actual inverse-rapidity chart w=1/u the two
half-shifts are w/(1±iw/2). The correction of order n
has a regular analytic coefficient and exactly the
shifted-power derivative (s−n)c at w=0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def wShift(c w:ℂ):ℂ:=w/(1+c*w)
def shiftedField(s:Vec4)(B:ℂ→Vec4)(c w:ℂ):Vec4:=fun a=>
  (1+c*w)^(s a)*B (wShift c w) a

theorem wShift_analytic(c:ℂ):AnalyticAt ℂ (wShift c) 0:=by
  unfold wShift
  have P:AnalyticAt ℂ (fun w:ℂ=>1+c*w) 0:=by fun_prop
  have A:AnalyticAt ℂ (fun w:ℂ=>w) 0:=analyticAt_id
  exact A.div P (by simp)

theorem shiftedField_analytic(s:Vec4)(B:ℂ→Vec4)(c:ℂ)
    (H:∀a,AnalyticAt ℂ (fun w=>B w a) 0)(a:Fin 4):AnalyticAt ℂ (fun w=>shiftedField s B c w a) 0:=by
  have P:AnalyticAt ℂ (fun w:ℂ=>1+c*w) 0:=by fun_prop
  have E:=P.cpow (analyticAt_const (v:=s a)) (by simp:1+c*(0:ℂ)∈slitPlane)
  have A:AnalyticAt ℂ (fun w=>B w a) (wShift c 0):=by simpa [wShift] using H a
  exact E.mul (A.comp (wShift_analytic c))

theorem shiftedField_reflect(s:Vec4)(B:ℂ→Vec4)(H:Function.Even B)(c w:ℂ):
    shiftedField s B c (-w)=shiftedField s B (-c) w:=by
  have E:1+c*(-w)=1+(-c)*w:=by ring
  ext a
  unfold shiftedField wShift
  rw [E,neg_div,H]

def shiftCorrection(s:Vec4)(v:Vec4)(n:ℕ)(c w:ℂ):Vec4:=fun a=>
  ((1+c*w)^(s a)/(1+c*w)^n)*v a

theorem shiftCorrection_zero(s v:Vec4)(n:ℕ)(c:ℂ):shiftCorrection s v n c 0=v:=by
  ext a
  simp [shiftCorrection]

theorem shiftCorrection_reflect(s v:Vec4)(n:ℕ)(c w:ℂ):
    shiftCorrection s v n c (-w)=shiftCorrection s v n (-c) w:=by
  have E:1+c*(-w)=1+(-c)*w:=by ring
  ext a
  unfold shiftCorrection
  rw [E]

theorem shiftCorrection_local(s v:Vec4)(n:ℕ)(c:ℂ)(a:Fin 4):
    (fun w=>shiftCorrection s v n c w a)=ᶠ[𝓝 0]
      (fun w:ℂ=>(1+c*w)^(s a-(n:ℂ))*v a):=by
  have C:ContinuousAt (fun w:ℂ=>1+c*w) 0:=by fun_prop
  have N:1+c*(0:ℂ)≠0:=by simp
  filter_upwards [C.eventually_ne N] with w W
  unfold shiftCorrection
  rw [cpow_sub _ _ W,cpow_natCast]

theorem shiftCorrection_analytic(s v:Vec4)(n:ℕ)(c:ℂ)(a:Fin 4):
    AnalyticAt ℂ (fun w=>shiftCorrection s v n c w a) 0:=by
  rw [analyticAt_congr (shiftCorrection_local s v n c a)]
  have P:AnalyticAt ℂ (fun w:ℂ=>1+c*w) 0:=by fun_prop
  exact (P.cpow (analyticAt_const (v:=s a-(n:ℂ))) (by simp:1+c*(0:ℂ)∈slitPlane)).mul analyticAt_const

theorem shiftCorrection_jet(s v:Vec4)(n:ℕ)(c:ℂ)(a:Fin 4):
    HasDerivAt (fun w=>shiftCorrection s v n c w a) ((s a-(n:ℂ))*c*v a) 0:=
  ((shifted_power_hasDeriv (s a-(n:ℂ)) c).mul_const (v a)).congr_of_eventuallyEq
    (shiftCorrection_local s v n c a)

theorem shiftedField_add_monomial(s:Vec4)(B:ℂ→Vec4)(v:Vec4)(n:ℕ)(c w:ℂ):
    shiftedField s (fun z a=>B z a+z^n*v a) c w=
      fun a=>shiftedField s B c w a+w^n*shiftCorrection s v n c w a:=by
  ext a
  unfold shiftedField wShift shiftCorrection
  dsimp only
  rw [div_pow,mul_add]
  ring

#print axioms shiftedField_analytic
#print axioms shiftCorrection_jet
#print axioms shiftedField_add_monomial
end AdS5CFT4.Perturbative.QSC.MixedQ
