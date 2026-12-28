import AdS5CFT4.Gauge.BulkSoundMaster
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! Actual black-brane EF time coordinate in the sound units.
Set x=√u=1/r, t=2V+J(x), z=2Z (and both transverse coordinates
scaled by 2). Dividing the dimensionless Schwarzschild line element
by four gives the original EF brane with lapse r²−r⁻².
The commonly used ingoing master factor f^(-iw/2) differs from
the actual EF phase by an everywhere smooth nonzero factor. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Real Complex Set Filter
open scoped Topology

def efClock(x:ℝ):ℝ:=Real.log ((1+x)/(1-x))/2+Real.arctan x
def regularClock(x:ℝ):ℝ:=Real.log (1+x)+Real.log (1+x^2)/2+Real.arctan x

theorem actual_clock_derivative {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):
    HasDerivAt efClock (2/(1-x^4)) x:=by
  have p:0<1+x:=by linarith [hx.1]
  have n:0<1-x:=by linarith [hx.2]
  have F:1-x^4≠0:=by
    have E:(1-x)*(1+x)*(1+x^2)=1-x^4:=by ring
    rw [←E];positivity
  have A:=((hasDerivAt_id' x).const_add 1)
  have B:=((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x))
  have D:=(((A.fun_div B n.ne').log (div_pos p n).ne').div_const 2).fun_add (Real.hasDerivAt_arctan x)
  unfold efClock
  apply D.congr_deriv
  field_simp [p.ne',n.ne',F,show 1+x^2≠0 by positivity]
  ring

theorem actual_EF_metric {x:ℝ}(hx:x∈Ioo (0:ℝ) 1)(dV dx dz2:ℝ):
    (-(1-x^4)/x^2*(2*dV+deriv efClock x*dx)^2+
      (2*x*dx)^2/(x^4*(1-x^4))+4*dz2/x^2)/4=
      -(1/x^2-x^2)*dV^2-2*dV*dx/x^2+dz2/x^2:=by
  have xp:=hx.1
  have F:1-x^4≠0:=by
    rw [show 1-x^4=(1-x)*(1+x)*(1+x^2) by ring]
    exact mul_ne_zero (mul_ne_zero (sub_pos.mpr hx.2).ne' (by linarith [hx.1])) (by positivity)
  rw [(actual_clock_derivative hx).deriv]
  field_simp [xp.ne',F] <;>ring

theorem actual_ef_r_pullback {x:ℝ}(xp:0<x)(dV dx dz2:ℝ):
    -((1/x)^2-((1/x)⁻¹)^2)*dV^2+2*dV*(-dx/x^2)+(1/x)^2*dz2=
      -(1/x^2-x^2)*dV^2-2*dV*dx/x^2+dz2/x^2:=by
  field_simp [xp.ne'] <;>ring

theorem clock_log_identity {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):
    efClock x+Real.log (1-x^4)/2=regularClock x:=by
  have p:0<1+x:=by linarith [hx.1]
  have n:0<1-x:=by linarith [hx.2]
  have B:0<1+x^2:=by positivity
  unfold efClock regularClock
  rw [Real.log_div p.ne' n.ne',show 1-x^4=(1-x)*(1+x)*(1+x^2) by ring,
    Real.log_mul (mul_ne_zero n.ne' p.ne') B.ne',Real.log_mul n.ne' p.ne']
  ring

def regularPhase(w:ℂ)(x:ℝ):ℂ:=Complex.exp (-Complex.I*w*(regularClock x:ℂ))

theorem actual_ingoing_EF_phase {x:ℝ}(hx:x∈Ioo (0:ℝ) 1)(w:ℂ):
    ing w (x^2)*Complex.exp (-Complex.I*w*(efClock x:ℂ))=regularPhase w x:=by
  unfold ing regularPhase
  rw [←Complex.exp_add,show (x^2)^2=x^4 by ring]
  congr 1
  rw [←clock_log_identity hx]
  push_cast
  ring

theorem regular_phase_smooth_at_horizon(w:ℂ):
    ContDiffAt ℝ ⊤ (regularPhase w) 1:=by
  have H0:ContDiffAt ℝ ⊤ (fun x:ℝ=>Real.log (1+x)+Real.log (1+x^2)/2) 1:=by fun_prop (disch:=norm_num)
  have H:ContDiffAt ℝ ⊤ regularClock 1:=H0.add Real.contDiff_arctan.contDiffAt
  have C:ContDiffAt ℝ ⊤ (fun x:ℝ=>(regularClock x:ℂ)) 1:=Complex.ofRealCLM.contDiff.contDiffAt.comp 1 H
  unfold regularPhase
  fun_prop

theorem actual_phase_horizon(w:ℂ):regularPhase w 1=
    Complex.exp (-Complex.I*w*((3/2:ℝ)*Real.log 2+Real.pi/4:ℝ)):=by
  unfold regularPhase regularClock
  norm_num [Real.arctan_one]
  congr 1
  push_cast
  ring

theorem regular_phase_nonzero(w:ℂ)(x:ℝ):regularPhase w x≠0:=Complex.exp_ne_zero _

#print axioms actual_clock_derivative
#print axioms actual_EF_metric
#print axioms actual_ingoing_EF_phase
#print axioms regular_phase_smooth_at_horizon
end AdS5CFT4.Gauge.BulkSound.EF
