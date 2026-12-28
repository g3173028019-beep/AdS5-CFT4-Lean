import AdS5CFT4.Gauge.TopologicalAxionAction
import AdS5CFT4.Gauge.HotShearOnShell
/-! Real-time homogeneous axion Fourier mode. The original independent
axion action gives a pair of real canonical derivatives, whose complex
extension is used here. Only after identifying that actual KG divergence
and checking the true horizon and boundary amplitudes may we reuse the
already constructed retarded Volterra solution of the same operator. -/
noncomputable section
namespace AdS5CFT4.Gauge.Topological
open AdS5CFT4.Moduli.Black AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.ShearVolterra
open AdS5CFT4.Moduli
open Complex Filter Set
open scoped Topology

def timeMode(ω v:ℝ):ℂ:=Complex.exp (fourier ω*(v:ℂ))
def mode(L H ω v r:ℝ):ℂ:=timeMode ω v*radialProfile L H ω r

theorem time_mode_jet(ω v:ℝ):HasDerivAt (timeMode ω) (timeMode ω v*fourier ω) v:=by
  have A:=(((hasDerivAt_id' v).ofReal_comp).const_mul (fourier ω)).cexp
  apply A.congr_deriv
  simp [timeMode] <;> ring

theorem mode_v_jet(L H ω v r:ℝ):HasDerivAt (fun v=>mode L H ω v r) (fourier ω*mode L H ω v r) v:=by
  apply ((time_mode_jet ω v).mul_const (radialProfile L H ω r)).congr_deriv
  unfold mode;ring

theorem mode_r_jet {L H ω v r:ℝ}(rp:r≠0):
    HasDerivAt (mode L H ω v) (timeMode ω v*deriv (radialProfile L H ω) r) r:=by
  rw [(profile_areal_deriv L H ω rp).deriv]
  exact (profile_areal_deriv L H ω rp).const_mul (timeMode ω v)

/-- The complex extension of the actual radial momentum of
TopologicalAxionAction, with the Lorentzian retarded minus sign. -/
def thetaFluxR(L H G10 gs ω v r:ℝ):ℂ:=
  ((thetaKinetic L G10 gs*area L r:ℝ):ℂ)*((lapse L H r:ℂ)*deriv (mode L H ω v) r+
    deriv (fun v=>mode L H ω v r) v)
def thetaFluxV(L H G10 gs ω v r:ℝ):ℂ:=
  ((thetaKinetic L G10 gs*area L r:ℝ):ℂ)*deriv (mode L H ω v) r

theorem current_r_eq {L H ω v r:ℝ}(rp:r≠0)(G10 gs:ℝ):
    thetaFluxR L H G10 gs ω v r=(thetaKinetic L G10 gs:ℂ)*timeMode ω v*rawMomentum L H ω r:=by
  rw [thetaFluxR,(mode_r_jet rp).deriv,(mode_v_jet L H ω v r).deriv]
  unfold rawMomentum mode
  push_cast;ring

theorem current_v_eq {L H ω v r:ℝ}(rp:r≠0)(G10 gs:ℝ):
    thetaFluxV L H G10 gs ω v r=
      ((thetaKinetic L G10 gs*area L r:ℝ):ℂ)*timeMode ω v*deriv (radialProfile L H ω) r:=by
  rw [thetaFluxV,(mode_r_jet rp).deriv];ring

theorem theta_original_wave {L H G10 gs ω v r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)
    (small:‖freq L H ω‖<1/4):
    deriv (thetaFluxR L H G10 gs ω v) r+
      deriv (fun v=>thetaFluxV L H G10 gs ω v r) v=0:=by
  have rp:=hp.trans hr
  have R:(thetaFluxR L H G10 gs ω v)=ᶠ[𝓝 r]
      (fun r=>(thetaKinetic L G10 gs:ℂ)*timeMode ω v*rawMomentum L H ω r):=by
    filter_upwards [Ioi_mem_nhds rp] with s hs
    exact current_r_eq hs.ne' G10 gs
  rw [R.deriv_eq]
  have A:HasDerivAt (fun r=>(thetaKinetic L G10 gs:ℂ)*timeMode ω v*rawMomentum L H ω r)
      ((thetaKinetic L G10 gs:ℂ)*timeMode ω v*(-fourier ω*(area L r:ℂ)*deriv (radialProfile L H ω) r)) r:=
    (original_momentum_eq lp hp hr small).const_mul ((thetaKinetic L G10 gs:ℂ)*timeMode ω v)
  have V:(fun v=>thetaFluxV L H G10 gs ω v r)=
      (fun v=>((thetaKinetic L G10 gs*area L r:ℝ):ℂ)*timeMode ω v*deriv (radialProfile L H ω) r):=by
    funext v;exact current_v_eq rp.ne' G10 gs
  have B:=(((time_mode_jet ω v).const_mul ((thetaKinetic L G10 gs*area L r:ℝ):ℂ)).mul_const
    (deriv (radialProfile L H ω) r))
  rw [A.deriv,V,B.deriv]
  push_cast
  ring

theorem regular_horizon {L H ω:ℝ}(hp:0<H)(v:ℝ):
    mode L H ω v H=timeMode ω v ∧ DifferentiableAt ℝ (mode L H ω v) H:=by
  have E:=regular_ingoing_horizon L H ω hp
  refine ⟨by simp [mode,E.1],(mode_r_jet hp.ne').differentiableAt⟩

def thetaResponse (L H G10 gs ω x:ℝ):ℂ:=
  thetaFluxR L H G10 gs ω 0 (H/x)/profile (freq L H ω) x

theorem same_retarded_ratio {L H G10 G5 gs ω x:ℝ}(hp:0<H)(g5:0<G5)(hx:0<x):
    thetaResponse L H G10 gs ω x=
      ((thetaKinetic L G10 gs*(16*Real.pi*G5):ℝ):ℂ)*responseAt L H G5 ω x:=by
  have hr:=div_pos hp hx
  unfold thetaResponse responseAt
  rw [current_r_eq hr.ne']
  unfold rawMomentum momentumAt timeMode
  simp only [ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr g5.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

#print axioms theta_original_wave
#print axioms same_retarded_ratio
end AdS5CFT4.Gauge.Topological
