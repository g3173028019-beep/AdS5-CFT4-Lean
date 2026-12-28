import AdS5CFT4.Moduli.TrailingRetardedCurrent
/-! Ordered UV then small-frequency force-spectral limit. The real time source
is the physical boundary time, and the longitudinal canonical action differs
from the transverse one at all radii by the same positive constant. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Response
open Real Filter Set Volterra Black
open scoped Topology
def scale (long:Bool)(β:ℝ):ℝ:=if long then 1/(1-β^2) else 1
def areaHessian(long:Bool)(T L H β r p q:ℝ):ℝ:=T*deriv (deriv
  ((if long then longArea else transArea) L H r β (slope L H β r) p (q+timeJet L H β r*p))) 0/2
theorem actual_canonical {L H β r:ℝ}(hL:0<L)(hh:0<H)(hr:0<r)(v:β^2<1)(long:Bool)(T p q:ℝ):
    deriv (areaHessian long T L H β r p) q=scale long β*(radialP T L H β r*q+radialQ T L r*p):=by
  have mat:areaHessian long T L H β r p=fun x=>scale long β*((radialP T L H β r*x^2+2*radialQ T L r*p*x)/2):=by
    funext x;cases long
    · simpa [areaHessian,scale] using wave_frame hL hh hr v T p x
    · simp only [areaHessian,ite_true,Bool.true_eq,scale]
      rw [exact_polarizations hL hh hr v]
      calc _=(T*deriv (deriv (transArea L H r β (slope L H β r) p (x+timeJet L H β r*p))) 0)/(1-β^2)/2:=by ring
           _=_:=by rw [wave_frame hL hh hr v];ring
  rw [mat]
  have d:=(((((hasDerivAt_id q).pow 2).const_mul (radialP T L H β r)).add
    ((hasDerivAt_id q).const_mul (2*radialQ T L r*p))).div_const 2).const_mul (scale long β)
  exact (d.congr_deriv (by dsimp;ring)).deriv
def polarized(long:Bool)(T L H β ω x:ℝ):ℂ:=(scale long β:ℂ)*response T L H β ω x
def weight(long:Bool)(T L H β ω:ℝ):ℝ:=scale long β*radialQ T L (rs H β)/Complex.normSq (profile 2 (sig L H β ω) 0)
theorem ultraviolet {L H β ω:ℝ}(hL:0<L)(hh:0<H)(v:β^2<1)(hω:ω≠0)(h:‖sig L H β ω‖<1/4)(T:ℝ)(long:Bool):
    Tendsto (fun x=> -(polarized long T L H β ω x).im/ω) (𝓝[>] (0:ℝ)) (𝓝 (weight long T L H β ω)):=by
  let s:=sig L H β ω
  have C:=((profile_deriv 2 s 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have D:=(Complex.continuous_normSq.tendsto _).comp C
  apply ((tendsto_const_nhds (x:=scale long β*radialQ T L (rs H β))).div D (Complex.normSq_pos.mpr (UV_nonzero 2 h)).ne').congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with x hx hu
  have E:=cutoff_spectral hL hh v hω hx hu.le h T
  change scale long β*radialQ T L (rs H β)/Complex.normSq (profile 2 (sig L H β ω) x)= -(polarized long T L H β ω x).im/ω
  simp only [polarized,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero];rw [show -(scale long β*(response T L H β ω x).im)/ω=scale long β*(-(response T L H β ω x).im/ω) by ring,E];ring
theorem freq0 (L H β:ℝ):Tendsto (sig L H β) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have c:Continuous (sig L H β):=by unfold sig oscillate;fun_prop
  simpa [sig,oscillate] using (c.tendsto 0).mono_left nhdsWithin_le_nhds
def eta(long:Bool)(T L H β:ℝ):ℝ:=limUnder (𝓝[>] (0:ℝ)) fun ω=>limUnder (𝓝[>] (0:ℝ)) fun x=> -(polarized long T L H β ω x).im/ω
theorem spectral_low (long:Bool)(T L H β:ℝ):
    Tendsto (weight long T L H β) (𝓝[>] (0:ℝ)) (𝓝 (scale long β*radialQ T L (rs H β))):=by
  have C:=(Complex.continuous_normSq.tendsto (1:ℂ)).comp ((UV_tendsto 2).comp (freq0 L H β))
  have Z:=(tendsto_const_nhds (x:=scale long β*radialQ T L (rs H β))).div C (by simp : Complex.normSq 1≠0)
  simpa only [weight,Pi.div_def,Complex.normSq_one,div_one,Function.comp_def] using! Z
theorem eta_value {L H β:ℝ}(hL:0<L)(hh:0<H)(v:β^2<1)(T:ℝ)(long:Bool):
    eta long T L H β=scale long β*radialQ T L (rs H β):=by
  unfold eta;apply Tendsto.limUnder_eq;apply (spectral_low long T L H β).congr'
  have E:= (freq0 L H β).norm.eventually (Iio_mem_nhds (by norm_num:‖(0:ℂ)‖<1/4))
  filter_upwards [self_mem_nhdsWithin,E] with ω hp hs
  exact (ultraviolet hL hh v hp.out.ne' hs T long).limUnder_eq.symm
theorem eta_dictionary {gs α L r H β:ℝ}{N:ℕ}(hg:0<gs)(hr:0<r)(hα:0<α)(hL:0<L)(hh:0<H)(v:β^2<1)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)(long:Bool):
    eta long (stringTension α) L H β=scale long β*(Real.pi/2)*sqrt (4*Real.pi*gs*N)*(hawkingT L H)^2/c β:=by
  have d:=RetardedString.string_coefficient hg hr hα hL flux
  rw [eta_value hL hh v,radialQ,B,rs_sq v,hawkingT]
  rw [show sqrt (4*Real.pi*gs*N)=(stringTension α*L^2)*(2*Real.pi) by rw [d];field_simp]
  field_simp [hL.ne',(c_pos v).ne',Real.pi_ne_zero] <;> ring
#print axioms actual_canonical
#print axioms eta_dictionary
end AdS5CFT4.Moduli.Trailing.Response
