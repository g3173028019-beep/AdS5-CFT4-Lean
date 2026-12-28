import AdS5CFT4.Moduli.D3VolumeBlackSphere
import AdS5CFT4.Moduli.D3VolumeTauBlackWave
/-! Specialize the original ten-dimensional radial geometry to the
true neutral static black ansatz
e^(-10U/3)[ dr²/f +e^(2A)(-f dt²+dξ²)] + L²e^(2U)g_S5.
The actual internal Einstein row, independently of the external
Einstein equations, produces exactly the nonlinear static
breathing force. Radial τ has no internal stress in this
trace-reversed source, and the magnetic RR amplitude is fixed.
-/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp.BlackDiag
open Localized Ix Real Finset
open scoped BigOperators
def staticWarp (L:ℝ)(A U f:ℝ→ℝ)(t:ℝ):V:=
  fun i=>match i with
  | r=> -5*U t/3-log (f t)/2
  | x k=>A t-5*U t/3+(if k=0 then log (f t)/2 else 0)
  | s _=>innerWarp L U t
def staticWarpD (Ap Up f Fp:ℝ→ℝ)(t:ℝ):V:=
  fun i=>match i with
  | r=> -5*Up t/3-Fp t/(2*f t)
  | x k=>Ap t-5*Up t/3+(if k=0 then Fp t/(2*f t) else 0)
  | s _=>Up t
theorem actual_static_warp_jet {L t:ℝ}{A U f Ap Up Fp:ℝ→ℝ}
    (fp:0<f t)(dA:HasDerivAt A (Ap t) t)(dU:HasDerivAt U (Up t) t)
    (df:HasDerivAt f (Fp t) t)(i:Ix):
    HasDerivAt (fun z=>staticWarp L A U f z i) (staticWarpD Ap Up f Fp t i) t:=by
  have h:HasDerivAt (fun z=>log (f z)/2) (Fp t/(2*f t)) t:=by
    apply ((df.log fp.ne').div_const 2).congr_deriv;ring
  cases i with
  | r =>
    unfold staticWarp staticWarpD
    apply (((dU.const_mul (-5)).div_const 3).fun_sub h).congr_deriv
    ring
  | x k =>
    unfold staticWarp staticWarpD
    by_cases hk:k=0
    · simp only [if_pos hk]
      exact (outerWarp_jet dA dU).fun_add h
    · simp only [if_neg hk,add_zero]
      exact outerWarp_jet dA dU
  | s k=>exact innerWarp_jet L dU
theorem actual_static_radial_metric {L t:ℝ}{A U f:ℝ→ℝ}(fp:0<f t):
    gDg (staticWarp L A U f t) r r=exp (-10*U t/3)/f t:=by
  simp only [gDg,if_pos rfl,ite_true,sig,one_mul,staticWarp,E]
  rw [show 2*(-5*U t/3-log (f t)/2)= -10*U t/3-log (f t) by ring,exp_sub,exp_log fp]
theorem actual_static_time_metric {L t:ℝ}{A U f:ℝ→ℝ}(fp:0<f t):
    gDg (staticWarp L A U f t) (x 0) (x 0)= -exp (-10*U t/3)*exp (2*A t)*f t:=by
  simp only [gDg,if_pos rfl,ite_true,sig,eta,staticWarp,E]
  rw [show 2*(A t-5*U t/3+log (f t)/2)= -10*U t/3+2*A t+log (f t) by ring,
    exp_add,exp_add,exp_log fp];ring
theorem actual_static_space_metric (L:ℝ)(A U f:ℝ→ℝ)(t:ℝ){i:Fin 4}(i0:i≠0):
    gDg (staticWarp L A U f t) (x i) (x i)=exp (-10*U t/3)*exp (2*A t):=by
  simp only [gDg,if_pos rfl,ite_true,sig,eta,staticWarp,E,if_neg i0,one_mul,add_zero]
  rw [show 2*(A t-5*U t/3)= -10*U t/3+2*A t by ring,exp_add]
theorem actual_static_sphere_metric {L:ℝ}(lp:0<L)(A U f:ℝ→ℝ)(t:ℝ)(i:Fin 5):
    gDg (staticWarp L A U f t) (s i) (s i)=(breathingRadius L (U t))^2:=by
  simp only [gDg,if_pos rfl,ite_true,sig,one_mul,staticWarp,innerWarp]
  rw [E_inner lp,breathingRadius,mul_pow,←exp_natCast_mul]
  push_cast;ring
theorem static_traceD (Ap Up f Fp:ℝ→ℝ)(t:ℝ):
    sum10 (staticWarpD Ap Up f Fp t)-2*(staticWarpD Ap Up f Fp t r)=4*Ap t+Fp t/f t:=by
  unfold sum10 staticWarpD
  norm_num [Fin.sum_univ_succ];ring
theorem actual_static_external_volume (L:ℝ)(A U f:ℝ→ℝ)(t:ℝ):
    exp (staticWarp L A U f t r+∑i:Fin 4,staticWarp L A U f t (x i))=
      exp (4*A t-25*U t/3):=by
  congr 1
  unfold staticWarp
  norm_num [Fin.sum_univ_succ];ring
theorem actual_static_flux_factors {L:ℝ}(lp:0<L)(A U f:ℝ→ℝ)(t:ℝ):
    fluxAmplitude L (U t)*exp (staticWarp L A U f t r+∑i:Fin 4,staticWarp L A U f t (x i))=
      (4/L)*externalChartDensity A U (fun _=>t)∧
    fluxAmplitude L (U t)*(breathingRadius L (U t))^5=(4/L)*L^5:=by
  rw [actual_static_external_volume]
  have h:=coordinate_flux_factors lp (A t) (U t)
  refine ⟨?_,h.2⟩
  unfold externalChartDensity
  rw [show 4*(A t-5*U t/3)+(-5*U t/3)=4*A t-25*U t/3 by ring] at h
  exact h.1
/-- Original internal mixed Ricci diagonal at the sphere graph
origin, with its independently proved intrinsic round curvature.
This is the required breathing row in the actual black exterior,
rather than assuming an arbitrary-field 5D truncation. -/
theorem actual_static_internal_row {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U f Ap Up Fp:ℝ→ℝ}{upp:ℝ}
    (fp:∀z>R,0<f z)
    (dA:∀z>R,HasDerivAt A (Ap z) z)(dU:∀z>R,HasDerivAt U (Up z) z)
    (df:∀z>R,HasDerivAt f (Fp z) z)(ddU:HasDerivAt Up upp t)(i:Fin 5):
    internalMixedRicci (staticWarp L A U f) (innerWarp L U) t i=
      exp (10*U t/3)*(curvedS L (U t)-
        (f t*upp+(4*Ap t*f t+Fp t)*Up t)):=by
  rw [actual_inner_Ricci ht
    (fun z hz k=>actual_static_warp_jet (fp z hz) (dA z hz) (dU z hz) (df z hz) k)
    (fun z k=>rfl) (fun z k=>rfl) ddU i,static_traceD]
  have B:(E (staticWarp L A U f t r))⁻¹=exp (10*U t/3)*f t:=by
    unfold E staticWarp
    rw [show 2*(-5*U t/3-log (f t)/2)= -(10*U t/3+log (f t)) by ring,←exp_neg,neg_neg,exp_add,exp_log (fp t ht)]
  rw [show E (innerWarp L U t)=L^2*exp (2*U t) from E_inner lp (U t),div_eq_mul_inv (upp+(4*Ap t+Fp t/f t)*Up t),B]
  unfold curvedS
  have H:exp (10*U t/3)*exp (-16*U t/3)=exp (-2*U t):=by rw [←exp_add];congr 1;ring
  rw [mul_sub,show exp (10*U t/3)*(4/L^2*exp (-16*U t/3))=4/L^2*exp (-2*U t) by rw [←H];ring]
  rw [show -2*U t= -(2*U t) by ring,exp_neg]
  field_simp [lp.ne',(fp t ht).ne',(exp_pos (2*U t)).ne'] <;>ring
theorem volume_current_jet {A f Up:ℝ→ℝ}{t a Fp upp:ℝ}
    (dA:HasDerivAt A a t)(df:HasDerivAt f Fp t)(ddU:HasDerivAt Up upp t):
    HasDerivAt (Jvolume A f Up) (exp (4*A t)*(f t*upp+(4*a*f t+Fp)*Up t)) t:=by
  unfold Jvolume staticWeight
  apply ((((dA.const_mul 4).exp).fun_mul df).fun_mul ddU).congr_deriv
  ring
theorem actual_static_breathing_iff {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U f Ap Up Fp:ℝ→ℝ}{upp:ℝ}(fp:∀z>R,0<f z)
    (dA:∀z>R,HasDerivAt A (Ap z) z)(dU:∀z>R,HasDerivAt U (Up z) z)
    (df:∀z>R,HasDerivAt f (Fp z) z)(ddU:HasDerivAt Up upp t)(i:Fin 5):
    internalMixedRicci (staticWarp L A U f) (innerWarp L U) t i=frameSource L (U t) (s i)↔
      HasDerivAt (Jvolume A f Up) (exp (4*A t)*scalarForce L (U t)) t:=by
  rw [actual_static_internal_row lp ht fp dA dU df ddU,actual_RR_source lp,source_factor]
  change exp (10*U t/3)*(curvedS L (U t)-(f t*upp+(4*Ap t*f t+Fp t)*Up t))=
    exp (10*U t/3)*fluxScaled L (U t)↔_
  have J:=volume_current_jet (dA t ht) (df t ht) ddU
  constructor
  · intro h
    have eq:=mul_left_cancel₀ (exp_pos (10*U t/3)).ne' h
    apply J.congr_deriv
    unfold scalarForce;linear_combination -(exp (4*A t))*eq
  · intro h
    have eq:=mul_left_cancel₀ (exp_pos (4*A t)).ne' (J.unique h)
    unfold scalarForce at eq
    linear_combination -(exp (10*U t/3))*eq
#print axioms actual_static_radial_metric
#print axioms actual_static_time_metric
#print axioms actual_static_internal_row
#print axioms actual_static_breathing_iff
end AdS5CFT4.Moduli.VolumeWarp.BlackDiag
