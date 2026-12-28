import AdS5CFT4.Gauge.AxionIRCurvature
/-! Exact axion and dilaton equations on the original proper-radial
IR metric; the trace-reversed action is the same previously
measured IIB theta-gradient Einstein-frame action. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionIR
open Real Filter
open scoped Topology
def vol(a h ρ:ℝ):ℝ:=n h ρ*z a h ρ*(w h ρ)^2
def dφ(ρ:ℝ):ℝ:=(2/3)*κ*x ρ
def flux(a h ρ:ℝ):ℝ:=vol a h ρ*deriv (φ a h) ρ
theorem actual_vol_jet {h ρ:ℝ}(hh:0<h)(hr:0<ρ)(a:ℝ):
    HasDerivAt (vol a h) (vol a h ρ*theta ρ) ρ:=by
  unfold vol
  apply (((n_log_jet hh hr).mul (z_jet hh a ρ)).mul ((w_jet h ρ).pow 2)).congr_deriv
  norm_num [theta,slopes,Fin.sum_univ_succ]
  ring
theorem scalar_algebra {ρ:ℝ}(hr:0<ρ):
    (2/3)*κ*xd ρ+theta ρ*dφ ρ=8/3:=by
  rw [theta_actual]
  unfold dφ xd c
  field_simp [(x_pos hr).ne']
  ring_nf
  nlinarith only [ksq,congrArg (fun t:ℝ=>t*x ρ) ksq]
theorem actual_dilaton_EOM {a h ρ:ℝ}(ha:a≠0)(hh:0<h)(hr:0<ρ):
    HasDerivAt (flux a h) (vol a h ρ*exp (2*φ a h ρ)*a^2/(z a h ρ)^2) ρ:=by
  have E:(flux a h)=ᶠ[𝓝 ρ] (fun r=>vol a h r*dφ r):=by
    exact .of_forall fun r=>by unfold flux dφ;rw [(φ_jet hh a r).deriv]
  have J:=((actual_vol_jet hh hr a).mul ((x_jet ρ).const_mul ((2/3)*κ)))
  apply (J.congr_deriv ?_).congr_of_eventuallyEq E
  have X:vol a h ρ*exp (2*φ a h ρ)*a^2/(z a h ρ)^2=vol a h ρ*(8/3):=by
    rw [show vol a h ρ*exp (2*φ a h ρ)*a^2/(z a h ρ)^2=
      vol a h ρ*(exp (2*φ a h ρ)*a^2/(z a h ρ)^2) by ring,actual_axion_const ha hh]
  rw [X,←scalar_algebra hr]
  unfold dφ
  ring
def pointAxion(a:ℝ)(q:Dir→ℝ):ℝ:=a*q (some 1)
def replace(q:Dir→ℝ)(i:Dir)(s:ℝ)(j:Dir):ℝ:=if i=j then s else q j
theorem actual_axion_gradient(a:ℝ)(q:Dir→ℝ)(i:Dir):
    HasDerivAt (fun t=>pointAxion a (replace q i t)) (axGrad a i) (q i):=by
  by_cases E:i=some 1
  · subst i;simpa [pointAxion,replace,axGrad] using (hasDerivAt_id' (q (some 1))).const_mul a
  · simp [pointAxion,replace,axGrad,E];exact hasDerivAt_const _ _
def axFlux(a h:ℝ)(q:Dir→ℝ)(i:Dir):ℝ:=
    vol a h (q none)*exp (2*φ a h (q none))*axGrad a i/
      MagneticWall.diag (factors a h (q none)) i
theorem actual_axion_flux_divergence(a h:ℝ)(q:Dir→ℝ)(i:Dir):
    HasDerivAt (fun t=>axFlux a h (replace q i t) i) 0 (q i):=by
  by_cases E:i=some 1
  · subst i
    simp [axFlux,replace,axGrad]
    exact hasDerivAt_const _ _
  · simp [axFlux,axGrad,E]
    exact hasDerivAt_const _ _
#print axioms actual_vol_jet
#print axioms actual_dilaton_EOM
#print axioms actual_axion_gradient
#print axioms actual_axion_flux_divergence
end AdS5CFT4.Gauge.AxionIR
