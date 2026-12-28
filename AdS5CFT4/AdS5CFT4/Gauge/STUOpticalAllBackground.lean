import AdS5CFT4.Gauge.STUOpticalAllRows
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology
def optB(Q:Charge)(h u:ℝ):ℝ:=STUTensor.lapseC Q 1 h u
theorem optB_pos{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈Icc (0:ℝ) 1):0<optB Q h u:=by
  unfold optB STUTensor.lapseC
  positivity [STUTensor.b_pos qp h temp hu.1 hu.2,STUTensor.g_pos qp h u,hu.1]
theorem optAlphaBar_pos{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):0<αbar Q h u i:=by
  unfold αbar H STUTensor.a
  positivity [STUTensor.g_pos qp h u,qp i]
theorem optAlpha_pos{Q:Charge}{h u:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(up:0<u)(i:Fin 3):0<α Q h u i:=by
  unfold α H STUTensor.a
  positivity [STUTensor.g_pos qp h u,qp i]
theorem opt_sqrt_g_analytic(Q:Charge)(h u:ℝ)(qp:∀i,0≤Q i):AnalyticAt ℝ (fun t=>sqrt (STUTensor.g Q h t)) u:=by
  have G:AnalyticAt ℝ (STUTensor.g Q h) u:=by unfold STUTensor.g;fun_prop
  have L:AnalyticAt ℝ (fun t=>Real.log (STUTensor.g Q h t)) u:=G.log (STUTensor.g_pos qp h u)
  have H:AnalyticAt ℝ (fun t=>Real.log (STUTensor.g Q h t)/2) u:=by fun_prop
  have E:=H.rexp'
  have EQ:(fun t:ℝ=>sqrt (STUTensor.g Q h t))=(fun t:ℝ=>Real.exp (Real.log (STUTensor.g Q h t)/2)):=by
    funext t
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (STUTensor.g_pos qp h t)]
    congr 1 <;>ring
  rw [EQ]
  exact E
theorem optB_analytic(Q:Charge)(h u:ℝ)(qp:∀i,0≤Q i):AnalyticAt ℝ (optB Q h) u:=by
  have S:=opt_sqrt_g_analytic Q h u qp
  have S0:sqrt (STUTensor.g Q h u)≠0:=(sqrt_pos.mpr (STUTensor.g_pos qp h u)).ne'
  unfold optB STUTensor.lapseC STUTensor.b
  fun_prop (disch:=assumption)
theorem opt_alphaBar_analytic(Q:Charge)(h u:ℝ)(qp:∀i,0≤Q i)(i:Fin 3):
    AnalyticAt ℝ (fun t=>αbar Q h t i) u:=by
  have S:=opt_sqrt_g_analytic Q h u qp
  have S0:sqrt (STUTensor.g Q h u)≠0:=(sqrt_pos.mpr (STUTensor.g_pos qp h u)).ne'
  unfold αbar H
  fun_prop (disch:=assumption)
theorem opt_alpha_analytic(Q:Charge)(h u:ℝ)(qp:∀i,0≤Q i)(un:u≠0)(i:Fin 3):
    AnalyticAt ℝ (fun t=>α Q h t i) u:=by
  have S:=opt_sqrt_g_analytic Q h u qp
  have S0:sqrt (STUTensor.g Q h u)≠0:=(sqrt_pos.mpr (STUTensor.g_pos qp h u)).ne'
  unfold α H
  fun_prop (disch:=assumption)
theorem opt_mass_analytic(Q:Charge)(h u:ℝ)(hp:0<h)(qp:∀i,0≤Q i):AnalyticAt ℝ (mass Q h) u:=by
  have G0:STUTensor.g Q h u≠0:=(STUTensor.g_pos qp h u).ne'
  have H0:h^4≠0:=pow_ne_zero 4 hp.ne'
  have G:AnalyticAt ℝ (STUTensor.g Q h) u:=by unfold STUTensor.g;fun_prop
  unfold mass
  fun_prop (disch:=first | assumption | exact mul_ne_zero H0 G0)
theorem opt_black_analytic(Q:Charge)(h u:ℝ)(qp:∀i,0≤Q i):AnalyticAt ℝ (black Q h) u:=by
  have H:=optB_analytic Q h u qp
  change AnalyticAt ℝ (fun t=>(1-t)*optB Q h t) u
  fun_prop
#print axioms opt_sqrt_g_analytic
#print axioms opt_alpha_analytic
#print axioms opt_mass_analytic
end AdS5CFT4.Gauge.STUOpticalAll
