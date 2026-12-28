import AdS5CFT4.Moduli.AcceleratedPairRindler
/-! Euclidean continuation of the boost parameter gives the genuine
hyperbolic disk. Its angular period is read independently from the
smooth Cartesian metric at the origin, not from a presumed temperature.
Analytic continuation itself is the conventional thermal input. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Set Filter
open scoped Topology
abbrev Plane:=Fin 2→ℝ
def pDot(u v:Plane):ℝ:=u 0*v 0+u 1*v 1
def euclideanCartesian(L:ℝ)(p u v:Plane):ℝ:=
 L^2*(pDot u v-pDot p u*pDot p v/(1+pDot p p))
def polar(η θ:ℝ):Plane:=![sinh η*cos θ,sinh η*sin θ]
def polarEta(η θ:ℝ):Plane:=![cosh η*cos θ,cosh η*sin θ]
def polarTheta(η θ:ℝ):Plane:=![-sinh η*sin θ,sinh η*cos θ]
theorem actual_polar_eta(η θ:ℝ)(i:Fin 2):
 HasDerivAt (fun s=>polar s θ i) (polarEta η θ i) η:=by
 fin_cases i <;>exact (Real.hasDerivAt_sinh η).mul_const _
theorem actual_polar_theta(η θ:ℝ)(i:Fin 2):
 HasDerivAt (fun s=>polar η s i) (polarTheta η θ i) θ:=by
 fin_cases i
 · apply ((Real.hasDerivAt_cos θ).const_mul (sinh η)).congr_deriv
   simp [polarTheta,mul_neg,neg_mul]
 · exact (Real.hasDerivAt_sin θ).const_mul _
lemma polar_sq(η θ:ℝ):pDot (polar η θ) (polar η θ)=(sinh η)^2:=by
 simp [pDot,polar]
 linear_combination (sinh η)^2*Real.sin_sq_add_cos_sq θ
lemma eta_sq(η θ:ℝ):pDot (polarEta η θ) (polarEta η θ)=(cosh η)^2:=by
 simp [pDot,polarEta]
 linear_combination (cosh η)^2*Real.sin_sq_add_cos_sq θ
lemma theta_sq(η θ:ℝ):pDot (polarTheta η θ) (polarTheta η θ)=(sinh η)^2:=by
 simp [pDot,polarTheta]
 linear_combination (sinh η)^2*Real.sin_sq_add_cos_sq θ
lemma p_eta(η θ:ℝ):pDot (polar η θ) (polarEta η θ)=sinh η*cosh η:=by
 simp [pDot,polar,polarEta]
 linear_combination (sinh η*cosh η)*Real.sin_sq_add_cos_sq θ
lemma p_theta(η θ:ℝ):pDot (polar η θ) (polarTheta η θ)=0:=by simp [pDot,polar,polarTheta];ring
lemma eta_theta(η θ:ℝ):pDot (polarEta η θ) (polarTheta η θ)=0:=by simp [pDot,polarEta,polarTheta];ring
theorem actual_euclidean_disk(L η θ:ℝ):
 euclideanCartesian L (polar η θ) (polarEta η θ) (polarEta η θ)=L^2 ∧
 euclideanCartesian L (polar η θ) (polarTheta η θ) (polarTheta η θ)=L^2*(sinh η)^2 ∧
 euclideanCartesian L (polar η θ) (polarEta η θ) (polarTheta η θ)=0:=by
 unfold euclideanCartesian
 rw [polar_sq,eta_sq,theta_sq,p_eta,p_theta,eta_theta]
 constructor
 · rw [←Real.cosh_sq']
   field_simp [(Real.cosh_pos η).ne']
   nlinarith [Real.cosh_sq_sub_sinh_sq η]
 · simp
theorem euclidean_origin(L:ℝ)(u v:Plane):euclideanCartesian L 0 u v=L^2*pDot u v:=by
 simp [euclideanCartesian,pDot]
theorem euclidean_positive{L:ℝ}(hL:0<L)(p v:Plane)(hv:v≠0):
 0<euclideanCartesian L p v v:=by
 have H:pDot v v>0:=by
  unfold pDot
  by_contra! N
  have A:v 0=0:=by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  have B:v 1=0:=by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  apply hv
  funext i;fin_cases i <;>assumption
 have D:0<1+pDot p p:=by unfold pDot;nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
 have E:pDot v v*(1+pDot p p)-pDot p v*pDot p v=
    pDot v v+(p 0*v 1-p 1*v 0)^2:=by unfold pDot;ring
 unfold euclideanCartesian
 rw [sub_div' D.ne',E]
 positivity
theorem euclidean_continuous(L:ℝ)(u v:Plane):Continuous (fun p:Plane=>euclideanCartesian L p u v):=by
 have D:Continuous (fun p:Plane=>1+pDot p p):=by unfold pDot;fun_prop
 have E:∀p:Plane,1+pDot p p≠0:=fun p=>by unfold pDot;nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
 have C:Continuous (fun p:Plane=>pDot p u*pDot p v):=by unfold pDot;fun_prop
 unfold euclideanCartesian
 exact (continuous_const.sub (C.div D E)).const_mul _
def smallCircleRatio(β η:ℝ):ℝ:=β*sinh η/η
theorem actual_tip_ratio(β:ℝ):Tendsto (smallCircleRatio β) (𝓝[>]0) (𝓝 β):=by
 have H:HasDerivAt sinh 1 0:=by simpa using Real.hasDerivAt_sinh 0
 rw [hasDerivAt_iff_tendsto_slope] at H
 have E:Tendsto (fun η=>sinh η/η) (𝓝[>]0) (𝓝 1):=by
  apply (H.mono_left (nhdsWithin_mono _ (by intro a ha;exact (show 0<a from ha).ne'))).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with η hη
  simp [slope,vsub_eq_sub]
  ring
 have A:=E.const_mul β
 have B:Tendsto (fun x=>β*(sinh x/x)) (𝓝[>]0) (𝓝 β):=by simpa using A
 apply B.congr
 intro x
 unfold smallCircleRatio
 ring
theorem regular_angle_period(β:ℝ)
 (regular:Tendsto (smallCircleRatio β) (𝓝[>]0) (𝓝 (2*π))):β=2*π:=
 tendsto_nhds_unique (actual_tip_ratio β) regular
def endpointTemperature(c:ℝ):ℝ:=1/(2*π*c)
theorem physical_temperature{c β:ℝ}(hc:0<c)
 (regular:Tendsto (smallCircleRatio β) (𝓝[>]0) (𝓝 (2*π))):
 (c*β)⁻¹=endpointTemperature c:=by rw [regular_angle_period β regular];unfold endpointTemperature;ring
#print axioms actual_euclidean_disk
#print axioms euclidean_positive
#print axioms regular_angle_period
#print axioms physical_temperature
end AdS5CFT4.Moduli.AcceleratedPair
