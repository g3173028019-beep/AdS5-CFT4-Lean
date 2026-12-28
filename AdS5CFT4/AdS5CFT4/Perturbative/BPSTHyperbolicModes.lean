import AdS5CFT4.Perturbative.GiantMagnonProfile
import AdS5CFT4.Protected.ShearChordGeometry
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! # Independent transverse H³ radial wave and massive resolvent

The unit-curvature hyperbolic radial operator is in divergence form with
area 4π sinh²ρ. Its genuine continuum modes, threshold mode, and resolvent
are derived by conjugation with sinhρ. The Green kernel is normalized by a
test-function identity at the source, not merely a homogeneous ODE. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter MeasureTheory Set
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def lap (f:ℝ→ℝ) (r:ℝ):=deriv (fun t=>sinh t^2*deriv f t) r/sinh r^2
def lift (u:ℝ→ℝ) (r:ℝ):=u r/sinh r
theorem conjugate {r:ℝ} (R:0<r) {u du:ℝ→ℝ} {ddu:ℝ}
    (U:∀ᶠ t in 𝓝 r,HasDerivAt u (du t) t) (D:HasDerivAt du ddu r):
    lap (lift u) r=(ddu-u r)/sinh r:=by
  have A:0<sinh r:=sinh_pos_iff.mpr R
  have E:(fun t=>sinh t^2*deriv (lift u) t)=ᶠ[𝓝 r] fun t=>du t*sinh t-u t*cosh t:=by
    filter_upwards [lt_mem_nhds R,U] with t h J
    have S:0<sinh t:=sinh_pos_iff.mpr h
    change sinh t^2*deriv (fun x=>u x/sinh x) t=_
    rw [(J.fun_div (hasDerivAt_sinh t) S.ne').deriv];field_simp [S.ne']
  unfold lap;rw [E.deriv_eq,((D.fun_mul (hasDerivAt_sinh r)).fun_sub ((U.self_of_nhds).fun_mul (hasDerivAt_cosh r))).deriv]
  field_simp [A.ne'];ring

def incoming (ν r:ℝ):=if ν=0 then r else sin (ν*r)/ν
def wave (ν:ℝ):=lift (incoming ν)
theorem flat_wave {ν r:ℝ}:
    HasDerivAt (incoming ν) (cos (ν*r)) r ∧ HasDerivAt (fun s=>cos (ν*s)) (-ν^2*incoming ν r) r:=by
  have J:HasDerivAt (fun t:ℝ=>ν*t) ν r:=by simpa using (hasDerivAt_id r).const_mul ν
  by_cases V:ν=0
  · subst ν;rw [show incoming 0=id by funext x;simp [incoming] ];simp [hasDerivAt_id,hasDerivAt_const]
  · rw [show incoming ν=fun x=>sin (ν*x)/ν by funext x;simp [incoming,V] ];constructor
    · apply (J.sin.div_const ν).congr_deriv;field_simp [V]
    · apply J.cos.congr_deriv;field_simp [V]

theorem spectrum (ν:ℝ) {r:ℝ} (R:0<r):lap (wave ν) r= -(1+ν^2)*wave ν r:=by
  rw [wave,conjugate R (Eventually.of_forall (fun _=>flat_wave.1)) flat_wave.2];unfold lift;ring

def resolvent (μ r:ℝ):=exp (-μ*r)/(4*π*sinh r)
theorem resolvent_equation (μ:ℝ) {r:ℝ} (R:0<r):lap (resolvent μ) r=(μ^2-1)*resolvent μ r:=by
  let f:=fun t=>exp (-μ*t)/(4*π)
  let v:=fun t=>exp (-μ*t)*(-μ)/(4*π)
  have E:resolvent μ=lift f:=by funext t;unfold resolvent lift f;ring
  have F (t:ℝ):HasDerivAt f (v t) t:=by
    simpa [f,v] using (((hasDerivAt_id t).const_mul (-μ)).exp.div_const (4*π))
  have D:HasDerivAt v (μ^2*f r) r:=by
    apply (((((hasDerivAt_id r).const_mul (-μ)).exp).mul_const (-μ)).div_const (4*π)).congr_deriv
    unfold f;simp only [id_eq];ring
  rw [E,conjugate R (Eventually.of_forall F) D];unfold lift;ring

def compactDensity (μ:ℝ) (f df ddf:ℝ→ℝ) (r:ℝ):=exp (-μ*r)*
  (-sinh r*ddf r-2*cosh r*df r+(μ^2-1)*sinh r*f r)
theorem green_test {R:ℝ} (A:0<R) (μ:ℝ) (f df ddf:ℝ→ℝ)
    (F:∀t,HasDerivAt f (df t) t) (D:∀t,HasDerivAt df (ddf t) t)
    (C:Continuous ddf) (U:f R=0) (V:df R=0):
    (∫r in (0:ℝ)..R,compactDensity μ f df ddf r)=f 0:=by
  let p:=fun t=>exp (-μ*t)*(-sinh t*df t-(cosh t+μ*sinh t)*f t)
  have H (t:ℝ):HasDerivAt p (compactDensity μ f df ddf t) t:=by
    have E:=((hasDerivAt_id t).const_mul (-μ)).exp
    have S:=hasDerivAt_sinh t;have H:=hasDerivAt_cosh t
    apply (E.mul ((S.neg.mul (D t)).sub ((H.add (S.const_mul μ)).mul (F t)))).congr_deriv
    unfold compactDensity;simp only [id_eq,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.neg_apply];ring
  have Cf:Continuous f:=continuous_iff_continuousAt.mpr (fun t=>(F t).continuousAt)
  have Cd:Continuous df:=continuous_iff_continuousAt.mpr (fun t=>(D t).continuousAt)
  have CS:Continuous (compactDensity μ f df ddf):=by unfold compactDensity;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>H t) (CS.intervalIntegrable _ _)]
  simp [p,U,V]

theorem spectral_forward {T:ℝ} (P:0<T) (ν:ℝ) {r:ℝ} (R:0<r):
    2*wave ν r+(lap (wave ν) r-3*wave ν r)/(2*T)=
      (2-(4+ν^2)/(2*T))*wave ν r:=by rw [spectrum _ R];ring

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.green_test
#print axioms AdS5CFT4.Perturbative.Regge.H3.spectral_forward
