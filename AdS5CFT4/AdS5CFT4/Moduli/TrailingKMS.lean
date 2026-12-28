import AdS5CFT4.Moduli.TrailingKubo
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Quantum KMS is a separate state premise, not an inference from a
classical Lorentzian string. The real quantum detailed-balance multiplier
has a removable zero-frequency limit. Together with the independent D3
flux this gives the transverse and longitudinal broadening coefficients. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Response
open Real Filter Set Volterra Black
open scoped Topology
def boseFactor (temp ω:ℝ):ℝ:=ω*(exp (ω/temp)+1)/(exp (ω/temp)-1)
theorem bose_limit {temp:ℝ}(h:0<temp):Tendsto (boseFactor temp) (𝓝[>] (0:ℝ)) (𝓝 (2*temp)):=by
  have d : HasDerivAt (fun ω:ℝ=>exp (ω/temp)) (1/temp) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).div_const temp).exp
  have u:= (hasDerivAt_iff_tendsto_slope_left_right.mp d).2
  have m:Tendsto (fun ω:ℝ=>(exp (ω/temp)-1)/ω) (𝓝[>] 0) (𝓝 (1/temp)):=by
    apply u.congr;intro ω;simp [slope_def_field]
  have e:Tendsto (fun ω:ℝ=>exp (ω/temp)+1) (𝓝[>] 0) (𝓝 2):=by
    have cc:Continuous (fun ω:ℝ=>exp (ω/temp)+1):=by fun_prop
    convert (cc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) using 1;norm_num
  convert e.div m (by positivity:1/temp≠0) using 1
  · funext ω;unfold boseFactor;by_cases hw:ω=0 <;> simp [hw,div_div_eq_mul_div] <;>ring
  · field_simp [h.ne']
def wsT(L H β:ℝ):ℝ:=surfaceK L H β/(2*Real.pi)
theorem noise_from_KMS {L H β:ℝ}(hL:0<L)(hh:0<H)(v:β^2<1)(T:ℝ)(long:Bool)(noise:ℝ→ℝ)
    (KMS:noise=ᶠ[𝓝[>] (0:ℝ)] fun ω=>boseFactor (wsT L H β) ω*weight long T L H β ω):
    Tendsto noise (𝓝[>] (0:ℝ)) (𝓝 (2*wsT L H β*eta long T L H β)):=by
  have ht:0<wsT L H β:=by rw [wsT,genuine_temperature hL hh v,hawkingT];positivity [c_pos v]
  rw [eta_value hL hh v];exact ((bose_limit ht).mul (spectral_low long T L H β)).congr' KMS.symm
theorem noise_dictionary {gs α L H r β:ℝ}{N:ℕ}(hg:0<gs)(hr:0<r)(hα:0<α)(hL:0<L)(hh:0<H)(v:β^2<1)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)(long:Bool)(noise:ℝ→ℝ)
    (KMS:noise=ᶠ[𝓝[>] (0:ℝ)] fun ω=>boseFactor (wsT L H β) ω*weight long (stringTension α) L H β ω):
    Tendsto noise (𝓝[>] (0:ℝ)) (𝓝 (scale long β*Real.pi*sqrt (4*Real.pi*gs*N)*(hawkingT L H)^3/sqrt (c β))):=by
  have eq:2*wsT L H β*eta long (stringTension α) L H β=
      scale long β*Real.pi*sqrt (4*Real.pi*gs*N)*(hawkingT L H)^3/sqrt (c β):=by
    rw [wsT,genuine_temperature hL hh v,eta_dictionary hg hr hα hL hh v flux]
    have cp:=c_pos v;field_simp [cp.ne',(sqrt_pos_of_pos cp).ne']; rw [sq_sqrt cp.le] <;> ring
  rw [←eq];exact noise_from_KMS hL hh v _ long noise KMS
/-- Static response independently differentiates the *nonlinear* drag,
including the distinction between a transverse rotation and a speed change. -/
theorem drag_derivative {L H β:ℝ}(hL:0<L)(hh:0<H)(v:β^2<1)(T:ℝ):
    HasDerivAt (drag T L H) (-eta true T L H β) β ∧ -drag T L H β=β*eta false T L H β:=by
  have cp:=c_pos v;have E:=c_sq v
  have de:HasDerivAt c (-β/c β) β:=by
    apply ((((hasDerivAt_id β).pow 2).const_sub 1).sqrt (by linarith:1-β^2≠0)).congr_deriv
    dsimp [c];ring
  constructor
  · have de2:=(((hasDerivAt_id β).mul_const (H^2)).div (de.const_mul (L^2)) (mul_ne_zero (pow_ne_zero _ hL.ne') cp.ne')).const_mul (-T)
    rw [eta_value hL hh v,radialQ,B,rs_sq v];apply de2.congr_deriv
    simp only [id_eq,scale,ite_true,Bool.true_eq,one_mul];rw [←E];field_simp [cp.ne',hL.ne'];rw [E];ring
  · rw [eta_value hL hh v,radialQ,B,rs_sq v];simp [drag,scale];ring
#print axioms noise_dictionary
#print axioms drag_derivative
end AdS5CFT4.Moduli.Trailing.Response
