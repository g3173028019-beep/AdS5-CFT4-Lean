import AdS5CFT4.Protected.GlobalCylinderAngularNorm
/-! Actual angular Laplace operator of the same zonal modes used
in the CFT expansion and measured angular norm. In the physical
polar S³ metric, the derivative of the sin²θ flux gives exactly
−l(l+2) times the same finite Gegenbauer field on the regular chart. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Real Filter
open scoped Topology

def zonal(l:ℕ)(θ:ℝ):ℝ:=gegenOne l (cos θ)
def angularFlux(l:ℕ)(θ:ℝ):ℝ:=
 (l+1:ℝ)*cos ((l+1:ℝ)*θ)*sin θ-sin ((l+1:ℝ)*θ)*cos θ

theorem literal_mode_derivative(l:ℕ){θ:ℝ}(h:sin θ≠0):
 HasDerivAt (zonal l) (angularFlux l θ / sin θ^2) θ:=by
 have E:(zonal l)=ᶠ[𝓝 θ] fun t=>sin ((l+1:ℝ)*t)/sin t:=by
   filter_upwards [(continuous_sin.continuousAt (x:=θ)).eventually_ne h] with t ht
   apply (eq_div_iff ht).2
   exact sine_identity l t
 have D:HasDerivAt (fun t=>sin ((l+1:ℝ)*t)) (cos ((l+1:ℝ)*θ)*(l+1)) θ:=by
   simpa using ((hasDerivAt_id θ).const_mul (l+1:ℝ)).sin
 have H:=D.div (hasDerivAt_sin θ) h
 apply (H.congr_of_eventuallyEq E).congr_deriv
 unfold angularFlux
 congr 1
 ring

theorem literal_flux(l:ℕ){θ:ℝ}(h:sin θ≠0):
 sin θ^2*deriv (zonal l) θ=angularFlux l θ:=by
 rw [(literal_mode_derivative l h).deriv]
 field_simp [h]

theorem flux_derivative(l:ℕ)(θ:ℝ):
 HasDerivAt (angularFlux l) ((1-(l+1:ℝ)^2)*sin ((l+1:ℝ)*θ)*sin θ) θ:=by
 unfold angularFlux
 have A:=(((hasDerivAt_id θ).const_mul (l+1:ℝ)).cos.const_mul (l+1:ℝ)).mul (hasDerivAt_sin θ)
 have B:=(((hasDerivAt_id θ).const_mul (l+1:ℝ)).sin).mul (hasDerivAt_cos θ)
 convert A.sub B using 1
 · funext t; simp only [Pi.sub_apply,Pi.mul_apply,id_eq]
 · simp only [id_eq];ring

theorem physical_zonal_laplacian(l:ℕ){θ:ℝ}(h:sin θ≠0):
 deriv (fun t=>sin t^2*deriv (zonal l) t) θ/sin θ^2= -(l:ℝ)*(l+2)*zonal l θ:=by
 have E:(fun t=>sin t^2*deriv (zonal l) t)=ᶠ[𝓝 θ] angularFlux l:=by
   filter_upwards [(continuous_sin.continuousAt (x:=θ)).eventually_ne h] with t ht
   exact literal_flux l ht
 rw [((flux_derivative l θ).congr_of_eventuallyEq E).deriv]
 rw [←sine_identity l θ]
 unfold zonal
 field_simp [h] <;>ring

#print axioms literal_mode_derivative
#print axioms physical_zonal_laplacian
end AdS5CFT4.Protected.GlobalCylinder
