import AdS5CFT4.Gauge.RCurrentOPEMoments
import AdS5CFT4.Gauge.RCurrentOPEMetric
/-! Genuine fixed-profile first variation of the Euclidean Maxwell
action at T=0 in the thermal deformation ε=1/z_h⁴. Use actual
dimensionful z integrals and exact K moments. In the on-shell
interpretation the variation through the solution drops out only
under the explicitly stated fixed-source stationarity and zero IR
boundary-work hypotheses. No full high-q black-brane BVP claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentOPE
open Real Filter Set MeasureTheory
open AdS4CFT3.DistantDiskFLM.DiracBessel AdS5CFT4.Protected.BoundaryPhoton
open scoped Topology Interval

def transverseWork(q z:ℝ):ℝ:=z^3*(slope q z)^2
def temporalWork(q z:ℝ):ℝ:=z^3*q^2*(profile q z)^2
def momentKernel (ν x:ℝ):ℝ:=x^5*(bessel ν x)^2

theorem true_transverseWork {q z:ℝ}(hq:0<q)(hz:0<z):
    transverseWork q z=q⁻¹*momentKernel 0 (q*z):=by
  unfold transverseWork momentKernel
  rw [slope_matches hq hz]
  field_simp [hq.ne'] <;>ring
theorem true_temporalWork {q z:ℝ}(hq:0<q)(hz:0<z):
    temporalWork q z=q⁻¹*momentKernel 1 (q*z):=by
  unfold temporalWork momentKernel
  rw [profile_matches hq hz]
  unfold P
  field_simp [hq.ne'] <;>ring

theorem scaled_moment {ν q K:ℝ}(hq:0<q)
    (M:IntegrableOn (momentKernel ν) (Ioi (0:ℝ)))
    (E:(∫x in Ioi (0:ℝ),momentKernel ν x)=K):
    IntegrableOn (fun z=>q⁻¹*momentKernel ν (q*z)) (Ioi (0:ℝ)) ∧
      (∫z in Ioi (0:ℝ),q⁻¹*momentKernel ν (q*z))=K/q^2:=by
  have A:IntegrableOn (fun z=>momentKernel ν (q*z)) (Ioi (0:ℝ)):=
    (integrableOn_Ioi_comp_mul_left_iff (momentKernel ν) 0 hq).mpr (by simpa using M)
  refine ⟨A.const_mul _,?_⟩
  rw [integral_const_mul,integral_comp_mul_left_Ioi (momentKernel ν) 0 hq,mul_zero,E]
  simp only [smul_eq_mul]
  field_simp [hq.ne'] <;>ring

theorem transverse_moment {q:ℝ}(hq:0<q):
    IntegrableOn (transverseWork q) (Ioi (0:ℝ)) ∧
    (∫z in Ioi (0:ℝ),transverseWork q z)=(16/15)/q^2:=by
  obtain ⟨A,B⟩:=scaled_moment (ν:=0) hq K0_moment.1 K0_moment.2
  refine ⟨A.congr_fun (fun z hz=>(true_transverseWork hq hz).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>true_transverseWork hq hz),B]
theorem temporal_moment {q:ℝ}(hq:0<q):
    IntegrableOn (temporalWork q) (Ioi (0:ℝ)) ∧
    (∫z in Ioi (0:ℝ),temporalWork q z)=(8/5)/q^2:=by
  obtain ⟨A,B⟩:=scaled_moment (ν:=1) hq K1_moment.1 K1_moment.2
  refine ⟨A.congr_fun (fun z hz=>(true_temporalWork hq hz).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>true_temporalWork hq hz),B]

/-- Coefficient of the metric deformation in the true Maxwell action
at fixed vacuum source, with divergent equal vacuum piece removed.
This is a tangent functional on the zero-temperature domain, not an
extension of the finite-temperature exterior beyond its horizon. -/
def tangentDensity(L g q z:ℝ):ℝ:= -L/(2*g^2)*transverseWork q z
def tangentAction(L g q:ℝ):ℝ:=∫z in Ioi (0:ℝ),tangentDensity L g q z
def tangentResponse(L g q:ℝ):ℝ:=2*tangentAction L g q

theorem actual_local_tangent {L g q:ℝ}(hl:0<L)(hg:0<g)(hq:0<q)(p:Y)(hz:0<p 0):
    HasDerivAt (fun e=>kineticDensity L g e q p) (tangentDensity L g q (p 0)) 0:=by
  have Z:ContinuousAt (fun e:ℝ=>black e (p 0)) 0:=by unfold black;fun_prop
  have A:∀ᶠ e:ℝ in 𝓝 (0:ℝ),0<black e (p 0):=Z.tendsto.eventually
    (Ioi_mem_nhds (by simp [black] : 0<black 0 (p 0)))
  have D:=((hasDerivAt_id' (0:ℝ)).const_mul (tangentDensity L g q (p 0))).const_add
    (kineticDensity L g 0 q p)
  have E:(fun e=>kineticDensity L g 0 q p+tangentDensity L g q (p 0)*e)=ᶠ[𝓝 (0:ℝ)] fun e=>kineticDensity L g e q p:=by
    filter_upwards [A] with e he
    have H:=true_metric_variation hl hg hq p hz he
    unfold tangentDensity transverseWork
    linear_combination -H
  simpa using D.congr_of_eventuallyEq E.symm

theorem true_tangent_action {L g q:ℝ}(hq:0<q):
    IntegrableOn (tangentDensity L g q) (Ioi (0:ℝ)) ∧
    tangentResponse L g q= -(L/g^2)*(16/15)/q^2:=by
  have J:IntegrableOn (fun z=> -L/(2*g^2)*transverseWork q z) (Ioi (0:ℝ)):=
    (transverse_moment hq).1.const_mul _
  refine ⟨J,?_⟩
  unfold tangentResponse tangentAction tangentDensity
  rw [integral_const_mul,(transverse_moment hq).2]
  ring

/-- The first on-shell source response equals the metric tangent,
provided the profile variation contributes no boundary work at fixed
UV source and no residual term at the receding IR end. These are
independent physical/stationarity assumptions, exposed here. -/
theorem selected_thermal_coefficient {L g q T:ℝ}(hq:0<q)
    (G:ℝ→ℝ)(d:ℝ)
    (differential:HasDerivAt G d 0)
    (work:ℝ)(fixedSourceAndIR:work=0)
    (firstVariation:d=tangentResponse L g q+work):
    d* (Real.pi*T)^4 = -(L/g^2)*(16/15)*(Real.pi*T)^4/q^2:=by
  rw [firstVariation,fixedSourceAndIR,add_zero,(true_tangent_action (L:=L) (g:=g) hq).2]
  ring

#print axioms transverse_moment
#print axioms temporal_moment
#print axioms actual_local_tangent
#print axioms true_tangent_action
#print axioms selected_thermal_coefficient
end AdS5CFT4.Gauge.RCurrentOPE
