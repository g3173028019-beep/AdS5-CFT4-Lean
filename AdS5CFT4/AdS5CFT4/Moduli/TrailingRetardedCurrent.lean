import AdS5CFT4.Moduli.TrailingWaveFrame
import AdS5CFT4.Moduli.TrailingSpectralFlux
/-! Retarded force on a displaced heavy quark. The response is the normal
canonical derivative of the actual quadratic NG area at its radial cutoff.
Only the spectral part has an unsubtracted UV limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Response
open Real Filter Volterra
open scoped Topology
def sig (L H β ω:ℝ):ℂ:=oscillate (ω*L^2/(c β*rs H β))
def mode (L H β ω r:ℝ):ℂ:=profile 2 (sig L H β ω) (rs H β/r)
def mom(T L H β ω r:ℝ):ℂ:=(radialP T L H β r:ℂ)*deriv (mode L H β ω) r+
  (radialQ T L r:ℂ)*oscillate ω*mode L H β ω r
def response(T L H β ω x:ℝ):ℂ:=mom T L H β ω (rs H β/x)/profile 2 (sig L H β ω) x
theorem boundary_clock {H β:ℝ}(hh:0<H)(v:β^2<1)(L:ℝ):
    Tendsto (timeTilt L H β) atTop (𝓝 0):=by
  have A:=Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have d:=A.comp (tendsto_id.atTop_div_const hh)
  have g:=A.comp ((tendsto_id.atTop_mul_const (sqrt_pos_of_pos (c_pos v))).atTop_div_const hh)
  change Tendsto (fun r:ℝ=>L^2/H*((arctan (r*sqrt (c β)/H)-Real.pi/2)/sqrt (c β)-(arctan (r/H)-Real.pi/2))) atTop (𝓝 0)
  simpa [Function.comp_def] using
    ((((g.sub_const (Real.pi/2)).div_const (sqrt (c β))).sub (d.sub_const (Real.pi/2))).const_mul (L^2/H))
private theorem radial_deriv (L H β ω:ℝ){x:ℝ}(rp:0<rs H β)(hx:0<x):
    deriv (mode L H β ω) (rs H β/x)= -((x:ℂ)^2)/(rs H β:ℂ)*liftSlope 2 (sig L H β ω) x:=by
  let R:=rs H β
  have nr : R/x≠0:=div_ne_zero rp.ne' hx.ne'
  have Rp:0<R:=rp
  have hr : R/(R/x)=x:=by field_simp [Rp.ne',hx.ne']
  have dr:HasDerivAt (fun r:ℝ=>R/r) (-R/(R/x)^2) (R/x):=by
    apply ((hasDerivAt_const (R/x) R).fun_div (hasDerivAt_id (R/x)) nr).congr_deriv;simp
  have sol:=(profile_deriv 2 (sig L H β ω) (R/(R/x))).scomp (R/x) dr
  apply HasDerivAt.deriv;apply sol.congr_deriv
  rw [hr,Complex.real_smul];push_cast
  change 0<R at rp;change _= -((x:ℂ)^2)/(R:ℂ)*_
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr hx.ne']
theorem actual_momentum {L H β ω x:ℝ}(hL:0<L)(hh:0<H)(v:β^2<1)(hx:0<x)(hu:x≤1)
    (small:‖sig L H β ω‖<1/4)(T:ℝ):
    mom T L H β ω (rs H β/x)=(radialQ T L (rs H β):ℂ)*oscillate ω*P 2 (sig L H β ω) x:=by
  let R:=rs H β;let s:=sig L H β ω
  have rp:0<R:=rs_pos hh v;have cp:=c_pos v
  have rel:=momentum_relation (2:Fin 5) small hx hu
  change (1-(x:ℂ)^4)*liftSlope 2 s x=s*(profile 2 s x-(x:ℂ)^2*P 2 s x) at rel
  have hphase : ((c β*R/L^2:ℝ):ℂ)*s=oscillate ω:=by
    dsimp [s,sig,oscillate,R];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr cp.ne',Complex.ofReal_ne_zero.mpr (rs_pos hh v).ne',Complex.ofReal_ne_zero.mpr hL.ne']
  have re:R/(R/x)=x:=by field_simp
  have mat : mom T L H β ω (R/x)=
      (radialQ T L R:ℂ)/(x:ℂ)^2*(-((c β*R/L^2:ℝ):ℂ)*((1-(x:ℂ)^4)*liftSlope 2 s x)+oscillate ω*profile 2 s x):=by
    rw [mom,radial_deriv L H β ω rp hx,mode]
    change _ * _+(radialQ T L (R/x):ℂ)*oscillate ω*profile 2 s (R/(R/x))=_
    rw [re];unfold radialP radialQ B;change _*( -((x:ℂ)^2)/(R:ℂ)*_)+_=_
    push_cast
    change T*(c β:ℂ)/((L:ℂ)^4)*(((R:ℂ)/x)^4-(R:ℂ)^4)*(-((x:ℂ)^2)/R*_) + _=_
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne',Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr hx.ne'];ring
  rw [mat,rel];change _=(radialQ T L R:ℂ)*oscillate ω*P 2 s x
  rw [show -((c β*R/L^2:ℝ):ℂ)*(s*(profile 2 s x-(x:ℂ)^2*P 2 s x))=
    -(((c β*R/L^2:ℝ):ℂ)*s)*(profile 2 s x-(x:ℂ)^2*P 2 s x) by ring,hphase]
  field_simp [Complex.ofReal_ne_zero.mpr hx.ne'];ring
theorem cutoff_spectral {L H β ω x:ℝ}(hL:0<L)(hh:0<H)(v:β^2<1)(hω:ω≠0)(hx:0<x)(hu:x≤1)
    (h:‖sig L H β ω‖<1/4)(T:ℝ):
    -(response T L H β ω x).im/ω=radialQ T L (rs H β)/Complex.normSq (profile 2 (sig L H β ω) x):=by
  have hp:=rs_pos hh v;have hc:=c_pos v
  have a : ω*L^2/(c β*rs H β)≠0:=by positivity
  have E:=conserved (2:Fin 5) a h hx hu
  have nz:profile 2 (sig L H β ω) x≠0:=by
    have b:=profile_bound (2:Fin 5) (sig L H β ω) ⟨x,hx.le,hu⟩
    change ‖profile 2 (sig L H β ω) x-1‖≤_ at b
    intro eq;rw [eq] at b;norm_num at b;linarith
  rw [response,actual_momentum hL hh v hx hu h]
  exact dissipative _ _ hω nz E
#print axioms actual_momentum
#print axioms cutoff_spectral
end AdS5CFT4.Moduli.Trailing.Response
