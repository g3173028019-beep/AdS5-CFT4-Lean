import AdS5CFT4.Gauge.GravityDressingMetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Actual radial displacement and transverse correction obtained by
solving the inhomogeneous linear FG conditions on a finite positive
UV cutoff b<z. Genuine ordinary integrals, including the actual
spatial derivative under the radial integral. The input fields and
derivatives have continuous extensions across the compact physical
slab; no expansion at the conformal boundary is required.
-/
noncomputable section
namespace AdS5CFT4.Gauge.GravityDressing
open Real Set Filter MeasureTheory
open AdS5CFT4.Protected.PBH (B X shift Dx)
open scoped Topology Interval

structure RadialH where
  rr:ℝ→X→ℝ
  rt:ℝ→X→B→ℝ
  grad:ℝ→X→B→ℝ
  rr_cont:∀x,Continuous (fun r=>rr r x)
  rt_cont:∀x i,Continuous (fun r=>rt r x i)
  spatial:∀r x i t,HasDerivAt (fun t=>rr r (shift x i t)) (grad r (shift x i t) i) t
  joint:∀x i,Continuous (fun p:ℝ×ℝ=>grad p.1 (shift x i p.2) i)

theorem shift0 (x:X)(i:B):shift x i 0=x:=by ext j;simp [shift]
theorem grad_cont (H:RadialH)(x:X)(i:B):Continuous (fun r=>H.grad r x i):=by
  have C:Continuous (fun r=>H.grad r (shift x i 0) i):=
    (H.joint x i).comp (continuous_id.prodMk continuous_const)
  simpa [shift0] using C

def scaleInt (b:ℝ)(f:ℝ→ℝ)(z:ℝ):ℝ:=z/2*(∫r in b..z,f r/r)
def vR (H:RadialH)(b z:ℝ)(x:X):ℝ:=scaleInt b (fun r=>H.rr r x) z
def vGrad (H:RadialH)(b z:ℝ)(x:X)(i:B):ℝ:=scaleInt b (fun r=>H.grad r x i) z
def vT (H:RadialH)(b z:ℝ)(x:X)(i:B):ℝ:=
  ∫r in b..z,H.rt r x i-vGrad H b r x i

theorem weighted_int {b z:ℝ}(hb:0<b)(hz:0<z){f:ℝ→ℝ}(C:Continuous f):
    IntervalIntegrable (fun r=>f r/r) MeasureTheory.volume b z:=by
  apply ContinuousOn.intervalIntegrable
  intro r hr
  exact (C.continuousAt.div continuousAt_id ((lt_min hb hz).trans_le hr.1).ne').continuousWithinAt

theorem scale_jet {b z:ℝ}(hb:0<b)(hz:0<z){f:ℝ→ℝ}(C:Continuous f):
    HasDerivAt (scaleInt b f) (scaleInt b f z/z+f z/2) z:=by
  have F:HasDerivAt (fun z=>∫r in b..z,f r/r) (f z/z) z:=
    intervalIntegral.integral_hasDerivAt_right (weighted_int hb hz C)
      (C.measurable.div measurable_id).aestronglyMeasurable.stronglyMeasurableAtFilter
      (C.continuousAt.div continuousAt_id hz.ne')
  unfold scaleInt
  apply (((hasDerivAt_id' z).div_const 2).fun_mul F).congr_deriv
  field_simp [hz.ne'] <;>ring

theorem vR_jet (H:RadialH){b z:ℝ}(hb:0<b)(hz:0<z)(x:X):
    HasDerivAt (fun z=>vR H b z x) (vR H b z x/z+H.rr z x/2) z:=
  scale_jet hb hz (H.rr_cont x)

theorem vGrad_cont (H:RadialH){b z:ℝ}(hb:0<b)(hz:0<z)(x:X)(i:B):
    ContinuousAt (fun z=>vGrad H b z x i) z:=(scale_jet hb hz (grad_cont H x i)).continuousAt

theorem actual_vR_spatial (H:RadialH){b z:ℝ}(hb:0<b)(hz:b≤z)(x:X)(i:B):
    HasDerivAt (fun t=>vR H b z (shift x i t)) (vGrad H b z x i) 0:=by
  have zp:0<z:=hb.trans_le hz
  let μ:Measure ℝ:=MeasureTheory.volume.restrict (Ioc b z)
  let F:ℝ→ℝ→ℝ:=fun t r=>H.rr r (shift x i t)/r
  let D:ℝ→ℝ→ℝ:=fun t r=>H.grad r (shift x i t) i/r
  have M (t:ℝ):Measurable (F t):=(H.rr_cont _).measurable.div measurable_id
  have N:Measurable (D 0):=by unfold D;rw [shift0];exact (grad_cont H x i).measurable.div measurable_id
  have I0:IntervalIntegrable (F 0) MeasureTheory.volume b z:=weighted_int hb zp (H.rr_cont _)
  have HM:Integrable (F 0) μ:=I0.1
  have GC:ContinuousOn (fun p:ℝ×ℝ=>D p.2 p.1) (Icc b z ×ˢ Icc (-1) 1):=
    (H.joint x i).continuousOn.div continuous_fst.continuousOn (fun p hp=>(hb.trans_le hp.1.1).ne')
  obtain ⟨C,BC⟩:=((isCompact_Icc (a:=b) (b:=z)).prod (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).exists_bound_of_continuousOn GC
  have J:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (x₀:=0) (F:=F) (F':=D) (s:=Ioo (-1:ℝ) 1) (bound:=fun _=>C)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t=>(M t).aestronglyMeasurable) HM N.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ:=MeasureTheory.volume) measurableSet_Ioc] with r hr
        intro t ht
        exact BC (r,t) ⟨⟨hr.1.le,hr.2⟩,⟨ht.1.le,ht.2.le⟩⟩)
    (integrable_const _)
    (by filter_upwards with r;intro t _;exact (H.spatial r x i t).div_const r)
  unfold vR vGrad scaleInt
  simp_rw [intervalIntegral.integral_of_le hz]
  change HasDerivAt (fun t=>z/2*(∫r,F t r ∂μ)) (z/2*(∫r,H.grad r x i/r ∂μ)) 0
  have E: D 0=(fun r=>H.grad r x i/r):=by funext r;unfold D;rw [shift0]
  rw [←E]
  exact J.2.const_mul _

theorem actual_vT_radial (H:RadialH){b z:ℝ}(hb:0<b)(hz:0<z)(x:X)(i:B):
    HasDerivAt (fun z=>vT H b z x i) (H.rt z x i-vGrad H b z x i) z:=by
  have C (r:ℝ)(rp:r∈Ioi (0:ℝ)):ContinuousAt (fun s=>H.rt s x i-vGrad H b s x i) r:=
    (H.rt_cont x i).continuousAt.sub (vGrad_cont H hb rp x i)
  have J:IntervalIntegrable (fun r=>H.rt r x i-vGrad H b r x i) MeasureTheory.volume b z:=by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    exact (C r ((lt_min hb hz).trans_le hr.1)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right J
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi C z hz) (C z hz)

theorem actual_FG_removal (H:RadialH){b z:ℝ}(hb:0<b)(hz:b≤z)(x:X)(i:B):
    2*(deriv (fun r=>vR H b r x) z-vR H b z x/z)=H.rr z x ∧
    deriv (fun r=>vT H b r x i) z+Dx (vR H b z) x i=H.rt z x i:=by
  constructor
  · rw [(vR_jet H hb (hb.trans_le hz) x).deriv]
    ring
  · rw [(actual_vT_radial H hb (hb.trans_le hz) x i).deriv]
    unfold Dx
    rw [(actual_vR_spatial H hb hz x i).deriv]
    ring

#print axioms vR_jet
#print axioms actual_vR_spatial
#print axioms actual_FG_removal
end AdS5CFT4.Gauge.GravityDressing
