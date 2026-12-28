import AdS5CFT4.Protected.BulkSourceNormalization
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.D3TubeFlux
open Real Set MeasureTheory Filter Metric AdS5CFT4.Protected.Witten
open scoped Topology
def den (x p:E4)(z:ℝ):ℝ:=dist x p^2+z^2
def G (x p:E4)(z:ℝ):ℝ:=1/(den x p z)^2
def Gz (x p:E4)(z:ℝ):ℝ:= -4*z/(den x p z)^3
theorem den_pos(x p:E4){z:ℝ}(zp:0<z):0<den x p z:=by unfold den;positivity
theorem actual_green_jet(x p:E4){z:ℝ}(zp:0<z):HasDerivAt (G x p) (Gz x p z) z:=by
  unfold G Gz
  have D:HasDerivAt (den x p) (2*z) z:=by
    unfold den;convert ((hasDerivAt_id' z).pow 2).const_add ((dist x p)^2) using 1 <;> first | (funext t;ring) | ring
  apply ((hasDerivAt_const z (1:ℝ)).div (D.pow 2) (pow_ne_zero 2 (den_pos x p zp).ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [(den_pos x p zp).ne'] <;>ring
theorem G_cont(x:E4){z:ℝ}(zp:0<z):Continuous (fun p=>G x p z):=by
  have C:Continuous (fun p=>den x p z):=by unfold den;fun_prop
  exact continuous_const.div (C.pow 2) (fun p=>pow_ne_zero 2 (den_pos x p zp).ne')
theorem Gz_cont(x:E4){z:ℝ}(zp:0<z):Continuous (fun p=>Gz x p z):=by
  have C:Continuous (fun p=>den x p z):=by unfold den;fun_prop
  exact continuous_const.div (C.pow 3) (fun p=>pow_ne_zero 3 (den_pos x p zp).ne')
theorem G_bound(x p:E4){z:ℝ}(zp:0<z):‖G x p z‖≤1/z^4:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold G;positivity),G,show z^4=(z^2)^2 by ring]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact pow_le_pow_left₀ (sq_nonneg z) (by unfold den; nlinarith [sq_nonneg (dist x p)]) 2
theorem Gz_bound(x p:E4){z:ℝ}(zp:0<z):‖Gz x p z‖≤4/z^5:=by
  rw [Real.norm_eq_abs,Gz,abs_div,abs_of_pos (pow_pos (den_pos x p zp) _),abs_of_neg (show -4*z<0 by linarith)]
  calc _=4*z/(den x p z)^3:=by ring
       _≤4*z/(z^2)^3:=div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (sq_nonneg z) (by unfold den;nlinarith [sq_nonneg (dist x p)]) _)
       _=_:=by field_simp [zp.ne'] <;>ring
/-- Actual D3 harmonic function for an arbitrary finite positive source
measure supported in the known transverse four-plane. -/
def H (μ:Measure E4)(h Q:ℝ)(x:E4)(z:ℝ):ℝ:=h+Q*(∫p,G x p z ∂μ)
theorem actual_H_jet (μ:Measure E4)[IsFiniteMeasure μ](h Q:ℝ)(x:E4){z:ℝ}(zp:0<z):
    HasDerivAt (H μ h Q x) (Q*(∫p,Gz x p z ∂μ)) z:=by
  have fi:Integrable (fun p=>G x p z) μ:=(integrable_const (1/z^4)).mono' (G_cont x zp).aestronglyMeasurable (.of_forall fun p=>G_bound x p zp)
  let U:=Ioi (z/2)
  have nu:U∈𝓝 z:=Ioi_mem_nhds (by linarith)
  have fm:∀ᶠ t in 𝓝 z,AEStronglyMeasurable (fun p=>G x p t) μ:=by
    filter_upwards [nu] with t ht;exact (G_cont x (by change z/2<t at ht;linarith)).aestronglyMeasurable
  have b:∀ᵐ p ∂μ,∀t∈U,‖Gz x p t‖≤4/(z/2)^5:=.of_forall fun p t ht=>by
    have ht':z/2<t:=ht
    exact (Gz_bound x p (by linarith)).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) ht'.le _))
  have d:∀ᵐ p ∂μ,∀t∈U,HasDerivAt (G x p) (Gz x p t) t:=.of_forall fun p t ht=>actual_green_jet x p (by change z/2<t at ht;linarith)
  have K:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t p=>G x p t) (F':=fun t p=>Gz x p t) (bound:=fun _=>4/(z/2)^5) nu fm fi (Gz_cont x zp).aestronglyMeasurable b (integrable_const _) d).2
  convert (K.const_mul Q).const_add h using 1
  funext t;unfold H;ring
theorem actual_peak(x p:E4){z:ℝ}(zp:0<z):
    (-z/(2*π^2))*Gz x p z=boundaryPeak 3 z x p:=by
  have c:(kernelMass 4 (3:ℝ))⁻¹=2/π^2:=by have J:=source_prefactor (d:=3) (by norm_num); norm_num at J; exact J
  unfold boundaryPeak scalarBulkKernel Gz den
  rw [div_eq_mul_inv _ (kernelMass 4 3),c,show (3:ℝ)-4= -1 by norm_num,Real.rpow_neg_one]
  norm_num [Real.rpow_natCast]
  field_simp [zp.ne',Real.pi_ne_zero,show dist x p^2+z^2≠0 by positivity] <;>ring
/-- Normalized circle-integrated F5 tube density; orientation and original
flat transverse Hodge relation are physical input. x is not CFT spacetime. -/
def tubeDensity (μ:Measure E4)(h Q:ℝ)(x:E4)(z:ℝ):ℝ:= -z*deriv (H μ h Q x) z/(2*π^2*Q)
theorem physical_tube (μ:Measure E4)[IsFiniteMeasure μ](h Q:ℝ)(qn:Q≠0)(x:E4){z:ℝ}(zp:0<z):
    tubeDensity μ h Q x z=∫p,boundaryPeak 3 z x p ∂μ:=by
  rw [tubeDensity,(actual_H_jet μ h Q x zp).deriv]
  have E:-z*(Q*(∫p,Gz x p z ∂μ))/(2*π^2*Q)=(-z/(2*π^2))*(∫p,Gz x p z ∂μ):=by field_simp [qn,Real.pi_ne_zero] <;>ring
  rw [E,←integral_const_mul]
  exact integral_congr_ae (.of_forall fun p=>actual_peak x p zp)
theorem density_limit {f:E4→ℝ}{x:E4}(hf:Integrable f)(hc:ContinuousAt f x):
    Tendsto (fun z:ℝ=>∫p,boundaryPeak 3 z x p*f p) (𝓝[>]0) (𝓝 (f x)):=
  boundary_source_recovered (d:=3) (by norm_num) hf hc
#print axioms actual_H_jet
#print axioms actual_peak
#print axioms physical_tube
#print axioms density_limit
end AdS5CFT4.Moduli.D3TubeFlux
