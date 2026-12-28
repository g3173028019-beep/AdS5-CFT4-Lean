import AdS5CFT4.Gauge.VaidyaStripVariation
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Actual split-strip area variations at a regular spacelike patch.
The two tangent jets of the deformed embedding are checked, and the
density derivative is integrated via local Lipschitz domination.
The record supplies regularity/domination assumptions only, not
the desired canonical corner equality. The single-region Euler–
Lagrange rows are explicit hypotheses for stationary branches. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Strip
open Real Set Filter MeasureTheory
open scoped Topology Interval
structure Segment (L m a b:ℝ) where
  X : ℝ→ℝ
  R : ℝ→ℝ
  u : ℝ→ℝ
  w : ℝ→ℝ
  length_pos : 0<L
  order : a≤b
  X_jet : ∀v∈Icc a b,HasDerivAt X (u v) v
  R_jet : ∀v∈Icc a b,HasDerivAt R (w v) v
  R_pos : ∀v∈Icc a b,0<R v
  spacelike : ∀v∈Icc a b,0<q L m (R v) (u v) (w v)
  X_EL : ∀v∈Icc a b,HasDerivAt (fun s=>pX L m (R s) (u s) (w s)) 0 v
  R_EL : ∀v∈Icc a b,HasDerivAt (fun s=>pR L m (R s) (u s) (w s)) (forceR L m (R v) (u v) (w v)) v
def basis (α β v:ℝ):ℝ:=α*v+β
def testCoord (h:ℝ→ℝ) (α β c η v:ℝ):ℝ:=h v+η*(basis α β v*c)
def testVel (h:ℝ→ℝ) (α c η v:ℝ):ℝ:=h v+η*(α*c)
theorem true_test_velocity {h:ℝ→ℝ} {v k:ℝ} (H:HasDerivAt h k v) (α β c η:ℝ):
    HasDerivAt (testCoord h α β c η) (k+η*(α*c)) v:=by
  apply (H.fun_add (((((hasDerivAt_id' v).const_mul α).add_const β).mul_const c).const_mul η)).congr_deriv
  ring
def worldPoint (v:ℝ):World:=fun i=>if i=0 then v else 0
@[simp] theorem worldPoint_time (v:ℝ):worldPoint v 0=v:=by simp [worldPoint]
namespace Segment
variable {L m a b:ℝ}
def movedDensity (S:Segment L m a b) (α β ξ ζ η v:ℝ):ℝ:=
  lag L m (testCoord S.R α β ζ η v) (testVel S.u α ξ η v) (testVel S.w α ζ η v)
def movedArea (S:Segment L m a b) (α β ξ ζ η:ℝ):ℝ:=
  ∫v in a..b,S.movedDensity α β ξ ζ η v
def rate (S:Segment L m a b) (α β ξ ζ v:ℝ):ℝ:=
  forceR L m (S.R v) (S.u v) (S.w v)*ζ*basis α β v+
    (pX L m (S.R v) (S.u v) (S.w v)*ξ+pR L m (S.R v) (S.u v) (S.w v)*ζ)*α
def current (S:Segment L m a b) (α β ξ ζ v:ℝ):ℝ:=
  (pX L m (S.R v) (S.u v) (S.w v)*ξ+pR L m (S.R v) (S.u v) (S.w v)*ζ)*basis α β v
theorem test_tangents (S:Segment L m a b) (α β ξ ζ η:ℝ) {v:ℝ} (V:v∈Icc a b):
    HasDerivAt (testCoord S.X α β ξ η) (testVel S.u α ξ η v) v ∧
    HasDerivAt (testCoord S.R α β ζ η) (testVel S.w α ζ η v) v:=
  ⟨true_test_velocity (S.X_jet v V) _ _ _ _,true_test_velocity (S.R_jet v V) _ _ _ _⟩
theorem actual_moved_density (S:Segment L m a b) (α β ξ ζ η:ℝ) {v:ℝ} (V:v∈Icc a b)
    (p:0<testCoord S.R α β ζ η v)
    (q0:0<q L m (testCoord S.R α β ζ η v) (testVel S.u α ξ η v) (testVel S.w α ζ η v)):
    areaDensity L (fun _=>m) (testCoord S.X α β ξ η) (testCoord S.R α β ζ η) (worldPoint v)=
      S.movedDensity α β ξ ζ η v:=by
  obtain ⟨X,R⟩:=S.test_tangents α β ξ ζ η V
  apply actual_area_density (u:=testVel S.u α ξ η v) (w:=testVel S.w α ζ η v)
  · simpa only [worldPoint_time] using X
  · simpa only [worldPoint_time] using R
  · simpa only [worldPoint_time] using p
  · exact S.length_pos
  · simpa only [worldPoint_time] using q0
theorem density_rate (S:Segment L m a b) (α β ξ ζ:ℝ) {v:ℝ} (V:v∈Icc a b):
    HasDerivAt (fun η=>S.movedDensity α β ξ ζ η v) (S.rate α β ξ ζ v) 0:=by
  have J(k d:ℝ):HasDerivAt (fun η:ℝ=>k+η*d) d 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add k
  have P:0<S.R v+0*(basis α β v*ζ):=by simpa using S.R_pos v V
  have Q:0<q L m (S.R v+0*(basis α β v*ζ)) (S.u v+0*(α*ξ)) (S.w v+0*(α*ζ)):=by simpa using S.spacelike v V
  apply (action_differential S.length_pos (hasDerivAt_const (0:ℝ) m) (J (S.R v) _) (J (S.u v) _) (J (S.w v) _) P Q).congr_deriv
  simp only [zero_mul,add_zero,mul_zero]
  unfold rate
  ring
theorem current_jet (S:Segment L m a b) (α β ξ ζ:ℝ) {v:ℝ} (V:v∈Icc a b):
    HasDerivAt (S.current α β ξ ζ) (S.rate α β ξ ζ v) v:=by
  apply ((((S.X_EL v V).mul_const ξ).fun_add ((S.R_EL v V).mul_const ζ)).fun_mul
    (((hasDerivAt_id' v).const_mul α).add_const β)).congr_deriv
  unfold rate basis
  ring
structure AdmissibleTest (S:Segment L m a b) (α β ξ ζ:ℝ) where
  neighborhood : Set ℝ
  openAt : neighborhood∈𝓝 (0:ℝ)
  bound : ℝ→ℝ
  regular : ∀ᶠ η in 𝓝 (0:ℝ),∀v∈Icc a b,
    0<testCoord S.R α β ζ η v ∧
    0<q L m (testCoord S.R α β ζ η v) (testVel S.u α ξ η v) (testVel S.w α ζ η v)
  measurable : ∀ᶠ η in 𝓝 (0:ℝ),AEStronglyMeasurable (S.movedDensity α β ξ ζ η) (volume.restrict (Ioc a b))
  base : IntegrableOn (S.movedDensity α β ξ ζ 0) (Ioc a b)
  rate_meas : AEStronglyMeasurable (S.rate α β ξ ζ) (volume.restrict (Ioc a b))
  lip : ∀ᵐ v ∂volume.restrict (Ioc a b),LipschitzOnWith (nnabs (bound v)) (fun η=>S.movedDensity α β ξ ζ η v) neighborhood
  bound_int : IntegrableOn bound (Ioc a b)
theorem actual_area_neighborhood (S:Segment L m a b) {α β ξ ζ:ℝ} (H:S.AdmissibleTest α β ξ ζ):
    (fun η=>∫v in a..b,areaDensity L (fun _=>m) (testCoord S.X α β ξ η) (testCoord S.R α β ζ η) (worldPoint v))
      =ᶠ[𝓝 (0:ℝ)] S.movedArea α β ξ ζ:=by
  filter_upwards [H.regular] with η hη
  unfold movedArea
  apply intervalIntegral.integral_congr
  intro v V
  rw [uIcc_of_le S.order] at V
  exact S.actual_moved_density α β ξ ζ η V (hη v V).1 (hη v V).2
theorem endpoint_action_jet (S:Segment L m a b) {α β ξ ζ:ℝ} (H:S.AdmissibleTest α β ξ ζ):
    HasDerivAt (S.movedArea α β ξ ζ) (S.current α β ξ ζ b-S.current α β ξ ζ a) 0:=by
  have D:=hasDerivAt_integral_of_dominated_loc_of_lip H.openAt H.measurable H.base H.rate_meas H.lip H.bound_int (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with v V
    exact S.density_rate α β ξ ζ ⟨V.1.le,V.2⟩)
  have I:IntervalIntegrable (S.rate α β ξ ζ) volume a b:=(intervalIntegrable_iff_integrableOn_Ioc_of_le S.order).mpr D.1
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v V=>by
    rw [uIcc_of_le S.order] at V;exact S.current_jet α β ξ ζ V) I
  unfold movedArea
  simp_rw [intervalIntegral.integral_of_le S.order] at E ⊢
  exact D.2.congr_deriv E
theorem endpoint_original_area_jet (S:Segment L m a b) {α β ξ ζ:ℝ} (H:S.AdmissibleTest α β ξ ζ):
    HasDerivAt (fun η=>∫v in a..b,areaDensity L (fun _=>m) (testCoord S.X α β ξ η) (testCoord S.R α β ζ η) (worldPoint v))
      (S.current α β ξ ζ b-S.current α β ξ ζ a) 0:=
  (S.endpoint_action_jet H).congr_of_eventuallyEq (S.actual_area_neighborhood H)
end Segment
#print axioms Segment.actual_moved_density
#print axioms Segment.endpoint_original_area_jet
end AdS5CFT4.Gauge.Vaidya.Strip
