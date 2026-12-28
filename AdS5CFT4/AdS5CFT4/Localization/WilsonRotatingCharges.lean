import AdS5CFT4.Localization.WilsonRotatingProfile
/-! True regulated canonical charges on the actual rotating
two-sheet F1 at finite radial cutoffs ε and R. The angular
momentum includes both sheets, with prefactor √λ/π; the
counterterm subtracts the actual boundary cosh ρ(ε), not
a dropped integration constant. Source hep-th/0604124
Eq.(4.11–4.13). -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonRotating

def ct(x:ℝ):ℝ:=cosh x/sinh x

theorem tanhD(k s:ℝ):HasDerivAt (fun z=>tanh (k*z)) (k/cosh (k*s)^2) s:=by
  have C:0<cosh (k*s):=cosh_pos _
  have A:=(Real.hasDerivAt_sinh (k*s)).comp s ((hasDerivAt_id' s).const_mul k)
  have B:=(Real.hasDerivAt_cosh (k*s)).comp s ((hasDerivAt_id' s).const_mul k)
  have H:=A.div B C.ne'
  change HasDerivAt (fun z=>sinh (k*z)/cosh (k*z))
    ((cosh (k*s)*(k*1)*cosh (k*s)-sinh (k*s)*(sinh (k*s)*(k*1)))/cosh (k*s)^2) s at H
  simp_rw [←tanh_eq_sinh_div_cosh] at H
  convert H using 1
  field_simp [C.ne']
  linear_combination -k*(cosh_sq_sub_sinh_sq (k*s))

theorem ctD{k s:ℝ}(K:0<k)(S:0<s):HasDerivAt (fun z=>ct (k*z)) (-k/sinh (k*s)^2) s:=by
  have P:0<sinh (k*s):=sinh_pos_iff.mpr (mul_pos K S)
  have A:=(Real.hasDerivAt_cosh (k*s)).comp s ((hasDerivAt_id' s).const_mul k)
  have B:=(Real.hasDerivAt_sinh (k*s)).comp s ((hasDerivAt_id' s).const_mul k)
  have H:=A.div B P.ne'
  change HasDerivAt (fun z=>cosh (k*z)/sinh (k*z))
    ((sinh (k*s)*(k*1)*sinh (k*s)-cosh (k*s)*(cosh (k*s)*(k*1)))/sinh (k*s)^2) s at H
  unfold ct
  convert H using 1
  field_simp [P.ne']
  linear_combination cosh_sq_sub_sinh_sq (k*s)

def jPrimitive(k s:ℝ):ℝ:=k*s-tanh (k*s)
def ePrimitive(k s:ℝ):ℝ:=k*s-ct (k*s)

theorem jPrime(k s:ℝ):HasDerivAt (jPrimitive k) (k*sin (theta k s)^2) s:=by
  unfold jPrimitive
  convert ((hasDerivAt_id' s).const_mul k).sub (tanhD k s) using 1
  rw [sinT,tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos (k*s)).ne']
  linear_combination -k*(cosh_sq_sub_sinh_sq (k*s))

theorem ePrime{k s:ℝ}(K:0<k)(S:0<s):HasDerivAt (ePrimitive k) (k*cosh (rho k s)^2) s:=by
  unfold ePrimitive
  convert ((hasDerivAt_id' s).const_mul k).sub (ctD K S) using 1
  rw [coshR K S]
  have P:0<sinh (k*s):=sinh_pos_iff.mpr (mul_pos K S)
  field_simp [P.ne']
  nlinarith [cosh_sq_sub_sinh_sq (k*s)]

def pref(lam:ℝ):ℝ:=sqrt lam/π
def chargeJ(k lam R:ℝ):ℝ:=pref lam*(∫s in (0:ℝ)..R,k*sin (theta k s)^2)
def chargeE(k lam ε R:ℝ):ℝ:=pref lam*(∫s in ε..R,k*cosh (rho k s)^2)
def subtractedE(k lam ε R:ℝ):ℝ:=chargeE k lam ε R-pref lam*cosh (rho k ε)

theorem physical_J(k lam R:ℝ):
    chargeJ k lam R=pref lam*(k*R-tanh (k*R)):=by
  have J:Continuous (fun s:ℝ=>k*sin (theta k s)^2):=by unfold theta;fun_prop
  unfold chargeJ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>jPrime k s) (J.intervalIntegrable _ _)]
  simp [jPrimitive]

theorem energy_L1{k ε R:ℝ}(K:0<k)(E:0<ε)(W:ε≤R):
    IntervalIntegrable (fun s=>k*cosh (rho k s)^2) volume ε R:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le W]
  have Rho:ContinuousOn (rho k) (Icc ε R):=by
    unfold rho
    apply continuous_arsinh.comp_continuousOn
    apply ContinuousOn.inv₀ (by fun_prop)
    intro s S
    exact (sinh_pos_iff.mpr (mul_pos K (E.trans_le S.1))).ne'
  exact continuousOn_const.mul ((continuous_cosh.comp_continuousOn Rho).pow 2)

theorem physical_E{k ε R:ℝ}(K:0<k)(E:0<ε)(W:ε≤R)(lam:ℝ):
    chargeE k lam ε R=pref lam*(k*R-ct (k*R)-k*ε+ct (k*ε)):=by
  unfold chargeE
  have H(s:ℝ)(S:s∈uIcc ε R):HasDerivAt (ePrimitive k) (k*cosh (rho k s)^2) s:=by
    rw [uIcc_of_le W] at S
    exact ePrime K (E.trans_le S.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H (energy_L1 K E W)]
  unfold ePrimitive
  ring

theorem actual_counterterm{k ε R:ℝ}(K:0<k)(E:0<ε)(W:ε≤R)(lam:ℝ):
    subtractedE k lam ε R-chargeJ k lam R= pref lam*(tanh (k*R)-ct (k*R)-k*ε):=by
  rw [subtractedE,physical_E K E W,physical_J,coshR K E]
  unfold ct
  ring

#print axioms physical_J
#print axioms physical_E
#print axioms actual_counterterm
end AdS5CFT4.Localization.WilsonRotating
