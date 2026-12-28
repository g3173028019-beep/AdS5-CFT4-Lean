import AdS5CFT4.Protected.GlobalCylinderZonalKG
import AdS5CFT4.Protected.GlobalKKZonalTriangle
/-! Actual angular integration by parts for selected regular global
S³ zonal scalar modes. These are exactly the previous independently
measured polar harmonics, including the complete actual sin²θ flux.
No angular momentum gradient projection is fitted to a cubic result. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Real MeasureTheory Set
open scoped Interval

def angEigen(l:ℕ):ℝ:=(l:ℝ)*(l+2)
def zonalD:ℕ→ℝ→ℝ
 | 0,_=>0
 | 1,t=> -2*sin t
 | n+2,t=> -2*sin t*zonal (n+1) t+2*cos t*zonalD (n+1) t-zonalD n t

lemma zonal_cont(l:ℕ):Continuous (zonal l):=(gegenOne_cont l).comp continuous_cos

theorem true_zonal_deriv(l:ℕ)(t:ℝ):HasDerivAt (zonal l) (zonalD l t) t:=by
 induction l using Nat.twoStepInduction with
 | zero=>
   change HasDerivAt (fun _ : ℝ=> (1:ℝ)) 0 t
   exact hasDerivAt_const t (1:ℝ)
 | one=>
   change HasDerivAt (fun s=>2*cos s) (-2*sin t) t
   convert (hasDerivAt_cos t).const_mul (2:ℝ) using 1 <;>ring
 | more n H K=>
   have E:=(((hasDerivAt_cos t).const_mul (2:ℝ)).mul K).sub H
   convert E using 1
   · funext s;rfl
   · change -2*sin t*zonal (n+1) t+2*cos t*zonalD (n+1) t-zonalD n t=_
     ring
lemma zonalD_cont(l:ℕ):Continuous (zonalD l):=by
 induction l using Nat.twoStepInduction with
 | zero=>exact continuous_const
 | one=>exact continuous_const.mul continuous_sin
 | more n H K=>
   exact (((continuous_const.mul continuous_sin).mul (zonal_cont (n+1))).add
      ((continuous_const.mul continuous_cos).mul K)).sub H

/-- The physical angular flux continues smoothly at both poles;
there is no hidden endpoint term despite the singular ratio chart. -/
theorem true_flux_everywhere(l:ℕ)(t:ℝ):angularFlux l t=sin t^2*zonalD l t:=by
 by_cases H:sin t=0
 · have E:=sine_identity l t
   rw [H,mul_zero] at E
   unfold angularFlux
   rw [H,←E]
   simp
 · rw [←(true_zonal_deriv l t).deriv,literal_flux l H]

lemma true_flux_derivative(l:ℕ)(t:ℝ):
 HasDerivAt (angularFlux l) (-(angEigen l)*sin t^2*zonal l t) t:=by
 apply (flux_derivative l t).congr_deriv
 rw [←sine_identity l t]
 unfold angEigen zonal
 ring

/-- Wronskian flux of a product against the third actual eigenfield. -/
def angularWronskian(a b c:ℕ)(t:ℝ):ℝ:=
 (angularFlux a t*zonal b t+zonal a t*angularFlux b t)*zonal c t-
 zonal a t*zonal b t*angularFlux c t

def gradDensity(a b c:ℕ)(t:ℝ):ℝ:=sin t^2*zonalD a t*zonalD b t*zonal c t
def productDensity(a b c:ℕ)(t:ℝ):ℝ:=sin t^2*zonal a t*zonal b t*zonal c t

theorem angular_wronskian_derivative(a b c:ℕ)(t:ℝ):
 HasDerivAt (angularWronskian a b c)
   (2*gradDensity a b c t-(angEigen a+angEigen b-angEigen c)*productDensity a b c t) t:=by
 have A:=true_zonal_deriv a t
 have B:=true_zonal_deriv b t
 have C:=true_zonal_deriv c t
 have FA:=true_flux_derivative a t
 have FB:=true_flux_derivative b t
 have FC:=true_flux_derivative c t
 have H:=(((FA.mul B).add (A.mul FB)).mul C).sub ((A.mul B).mul FC)
 convert H using 1
 · rfl
 · unfold gradDensity productDensity
   simp only [Pi.mul_apply,Pi.add_apply,true_flux_everywhere]
   ring

lemma angular_flux_zero(l:ℕ):angularFlux l 0=0:=by simp [angularFlux]
lemma angular_flux_pi(l:ℕ):angularFlux l π=0:=by
 have H:sin ((l+1:ℝ)*π)=0:=by exact_mod_cast sin_nat_mul_pi (l+1)
 simp [angularFlux,H]
lemma wronskian_origin(a b c:ℕ):angularWronskian a b c 0=0:=by simp [angularWronskian,angular_flux_zero]
lemma wronskian_boundary(a b c:ℕ):angularWronskian a b c π=0:=by simp [angularWronskian,angular_flux_pi]

lemma grad_cont(a b c:ℕ):Continuous (gradDensity a b c):=
 (((continuous_sin.pow 2).mul (zonalD_cont a)).mul (zonalD_cont b)).mul (zonal_cont c)
lemma product_cont(a b c:ℕ):Continuous (productDensity a b c):=
 (((continuous_sin.pow 2).mul (zonal_cont a)).mul (zonal_cont b)).mul (zonal_cont c)

def angularGradient(a b c:ℕ):ℝ:=4*π*(∫t in (0:ℝ)..π,gradDensity a b c t)

/-- True measured gradient triple of the same zonal harmonics:
∫Uc ∂θUa ∂θUb dΩ equals half the angular eigenvalue difference
times the actual triple overlap. Both pole fluxes vanish exactly.
Since the fields are zonal, S² tangent angular derivatives vanish;
thus this is the genuine unit-S³ gradient contraction. -/
theorem actual_angular_IBP(a b c:ℕ):angularGradient a b c=
  (angEigen a+angEigen b-angEigen c)/2*angularTriple a b c:=by
 have D:(∫t in (0:ℝ)..π,2*gradDensity a b c t-
  (angEigen a+angEigen b-angEigen c)*productDensity a b c t)=0:=by
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>angular_wronskian_derivative a b c t),
     wronskian_boundary,wronskian_origin,sub_zero]
   exact (((grad_cont a b c).const_mul (2:ℝ)).sub
     ((product_cont a b c).const_mul (angEigen a+angEigen b-angEigen c))).intervalIntegrable _ _
 rw [intervalIntegral.integral_sub (((grad_cont a b c).const_mul (2:ℝ)).intervalIntegrable 0 π)
   (((product_cont a b c).const_mul (angEigen a+angEigen b-angEigen c)).intervalIntegrable 0 π),
   intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at D
 unfold angularGradient angularTriple
 have E:(∫t in (0:ℝ)..π,gegenOne a (cos t)*gegenOne b (cos t)*gegenOne c (cos t)*sin t^2)=
  ∫t in (0:ℝ)..π,productDensity a b c t:=by
   apply intervalIntegral.integral_congr
   intro t _
   unfold productDensity zonal
   ring
 rw [E]
 linear_combination (2*π)*D

#print axioms true_zonal_deriv
#print axioms angular_wronskian_derivative
#print axioms actual_angular_IBP
end AdS5CFT4.Protected.GlobalCylinder
