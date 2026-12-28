import AdS5CFT4.Localization.JanusCutoff
/-! # Angular cancellation and scheme-independent finite radial intercept
The finite angular term survives the x-cutoff, then cancels only on
the actual S²×S² strip measure. After changing variable t=ε/R, the
radial cutoff integral has factor t⁻¹, and subtraction of its fixed
perimeter coefficient leaves the negative endpoint average. This is
an ordinary FTC limit, not a series expansion in the radial integrand.
-/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.JanusRadial
open JanusStrip JanusCutoff
theorem angular_form(y:ℝ):angular y=(1-cos (4*y))/8:=by
  unfold angular
  rw [show 4*y=2*(2*y) by ring,cos_two_mul_eq_one_sub,sin_two_mul];ring
theorem angular_mass:(∫y in (0:ℝ)..π/2,angular y)=π/16:=by
  have D(u:ℝ):HasDerivAt (fun y ↦y/8-sin (4*y)/32) (angular u) u:=by
    rw [angular_form]
    convert ((hasDerivAt_id u).div_const 8).sub (((hasDerivAt_id u).const_mul 4).sin.div_const 32) using 1
    · funext t;simp only [Pi.sub_apply,id_eq] <;> ring
    · simp only [id_eq,mul_one];ring
  have I:Continuous angular:=by unfold angular;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦D u) (I.intervalIntegrable _ _)]
  rw [show 4*(π/2)=2*π by ring,sin_two_pi];simp;ring
theorem angular_odd:(∫y in (0:ℝ)..π/2,angular y*cos (2*y))=0:=by
  have D(u:ℝ):HasDerivAt (fun y ↦(sin (2*y))^3/24) (angular u*cos (2*u)) u:=by
    convert ((((hasDerivAt_id u).const_mul 2).sin.pow 3).div_const 24) using 1
    · funext t;simp [id_eq]
    · simp only [id_eq,mul_one];unfold angular;rw [sin_two_mul];ring
  have I:Continuous (fun y:ℝ ↦angular y*cos (2*y)):=by unfold angular;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦D u) (I.intervalIntegrable _ _)]
  rw [show 2*(π/2)=π by ring,sin_pi];simp
theorem angular_constant(d:ℝ):
    (∫y in (0:ℝ)..π/2,angular y*(log (cosh d)+cos (2*y)*tanh d/4))=
       π/16*log (cosh d):=by
  have X(y:ℝ):angular y*(log (cosh d)+cos (2*y)*tanh d/4)=
    log (cosh d)*angular y+(tanh d/4)*(angular y*cos (2*y)):=by ring
  simp_rw [X]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,angular_mass,angular_odd];ring
  · exact (show Continuous (fun y:ℝ ↦log (cosh d)*angular y) by unfold angular;fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun y:ℝ ↦(tanh d/4)*(angular y*cos (2*y))) by unfold angular;fun_prop).intervalIntegrable _ _
def raw (f:ℝ→ℝ)(T t:ℝ):=(∫s in t..T,f s)/t
def perimeter (f:ℝ→ℝ)(T t:ℝ):=(∫s in (0:ℝ)..T,f s)/t
theorem subtract (f:ℝ→ℝ)(C:Continuous f)(T t:ℝ):
    raw f T t-perimeter f T t= -(∫s in (0:ℝ)..t,f s)/t:=by
  unfold raw perimeter
  have X:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (C.intervalIntegrable 0 t) (C.intervalIntegrable t T)
  rw [←X,add_div];ring
theorem finite (f:ℝ→ℝ)(C:Continuous f)(T:ℝ):
    Tendsto (fun t ↦raw f T t-perimeter f T t) (𝓝[>] 0) (𝓝 (-f 0)):=by
  simp_rw [subtract f C]
  let F:=fun t:ℝ ↦∫s in (0:ℝ)..t,f s
  have D:HasDerivAt F (f 0) 0:=(C.integral_hasStrictDerivAt 0 0).hasDerivAt
  have V:ContinuousAt (dslope F 0) 0:=continuousAt_dslope_same.mpr D.differentiableAt
  have Z:dslope F 0 0=f 0:=by rw [dslope_same,D.deriv]
  have L: Tendsto (fun t ↦ -dslope F 0 t) (𝓝[>] 0) (𝓝 (-f 0)):=by
    rw [←Z];exact V.tendsto.neg.mono_left nhdsWithin_le_nhds
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with t T0
  have N:t≠0:=ne_of_gt (show 0<t from T0)
  rw [dslope_of_ne _ N,slope,show F 0=0 by simp [F]]
  simp [F,vsub_eq_sub,smul_eq_mul,div_eq_mul_inv] <;> ring
#print axioms angular_constant
#print axioms finite
end AdS5CFT4.Localization.JanusRadial
