import AdS5CFT4.Gauge.VaidyaBallDeformation
import AdS5CFT4.Gauge.VaidyaBallPhysicalResponse
/-! From the real Lorentzian pointwise stationarity to integrated
area along an actual first-order deformed embedding. A uniform
integrable quotient bound and a.e. spacelike condition are explicit
regularity hypotheses, not the desired vanishing first variation.
For a sharp shell the exceptional interior crossing is one
measure-zero point, so the entire first response is recovered for
every such controlled deformed path. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Ball
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Gauge.ThermalBall
def pathExcess (tb R m:ℝ) (p V DV H DH:ℝ→ℝ) (t:ℝ):ℝ:=
  deformedDensity R m t (m*V t) (m*DV t) (m*DH t)
    (p (deformedV tb R m t (V t) (H t)))-angularWeight t
def pathQuotient (tb R m:ℝ) (p V DV H DH:ℝ→ℝ) (t:ℝ):ℝ:=
  pathExcess tb R m p V DV H DH t/m
def deformedAreaExcess (tb R m:ℝ) (p V DV H DH:ℝ→ℝ):ℝ:=
  ∫t:ℝ in Ioo 0 1,pathExcess tb R m p V DV H DH t
theorem shape_point_cont {tb R:ℝ} (rp:0<R) (p V DV H DH:ℝ→ℝ)
    (cont:∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),ContinuousAt p (vCoord tb R t)):
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      Tendsto (fun m=>pathQuotient tb R m p V DV H DH t) (𝓝[>] (0:ℝ))
        (𝓝 (ThermalBall.firstDensity t*p (vCoord tb R t))) :=by
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,cont] with t ht C
  exact deformed_linear_density rp ht tb (V t) (DV t) (H t) (DH t) C
theorem quotient_path_measurable (tb R m:ℝ) {p V DV H DH:ℝ→ℝ}
    (P:Measurable p) (MV:Measurable V) (MDV:Measurable DV) (MH:Measurable H) (MDH:Measurable DH):
    Measurable (pathQuotient tb R m p V DV H DH):=by
  unfold pathQuotient pathExcess deformedDensity deformedG deformedV angularWeight ang
  fun_prop
theorem controlled_deformed_response {tb R:ℝ} (rp:0<R) {p V DV H DH bound:ℝ→ℝ}
    (P:Measurable p) (MV:Measurable V) (MDV:Measurable DV) (MH:Measurable H) (MDH:Measurable DH)
    (cont:∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),ContinuousAt p (vCoord tb R t))
    (I:IntegrableOn bound (Ioo (0:ℝ) 1))
    (dom:∀ᶠ m in 𝓝[>] (0:ℝ),∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ‖pathQuotient tb R m p V DV H DH t‖≤bound t):
    Tendsto (fun m=>deformedAreaExcess tb R m p V DV H DH/m) (𝓝[>] (0:ℝ)) (𝓝 (shapeResponse tb R p)):=by
  have J:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioo (0:ℝ) 1))
    (F:=fun m=>pathQuotient tb R m p V DV H DH) (f:=fun t=>ThermalBall.firstDensity t*p (vCoord tb R t))
    bound (Eventually.of_forall fun m=>(quotient_path_measurable tb R m P MV MDV MH MDH).aestronglyMeasurable)
    dom I (shape_point_cont rp p V DV H DH cont)
  unfold deformedAreaExcess
  simp_rw [←integral_div]
  exact J
theorem sharp_continuousAt {s:ℝ} (hs:s≠0):ContinuousAt sharp s:=by
  rcases lt_or_gt_of_ne hs with h|h
  · have E:sharp =ᶠ[𝓝 s] (fun _:ℝ=>0):=by
      filter_upwards [Iio_mem_nhds h] with x hx
      have H:x<0:=hx
      change sharp x=0
      simp [sharp,not_lt.mpr H.le]
    exact (continuousAt_congr E).mpr continuousAt_const
  · have E:sharp =ᶠ[𝓝 s] (fun _:ℝ=>1):=by
      filter_upwards [Ioi_mem_nhds h] with x hx
      have H:0<x:=hx
      change sharp x=1
      simp [sharp,H]
    exact (continuousAt_congr E).mpr continuousAt_const
theorem sharp_ae_cont {tb R:ℝ} (rp:0<R):
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),ContinuousAt sharp (vCoord tb R t):=by
  filter_upwards [(volume.restrict (Ioo (0:ℝ) 1)).ae_ne (tb/R)] with t ht
  apply sharp_continuousAt
  intro A
  apply ht
  unfold vCoord at A
  exact (eq_div_iff rp.ne').mpr (by linarith [A])
theorem true_sharp_deformed_response {tb R:ℝ} (rp:0<R) (tp:0≤tb) {V DV H DH bound:ℝ→ℝ}
    (MV:Measurable V) (MDV:Measurable DV) (MH:Measurable H) (MDH:Measurable DH)
    (I:IntegrableOn bound (Ioo (0:ℝ) 1))
    (dom:∀ᶠ m in 𝓝[>] (0:ℝ),∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ‖pathQuotient tb R m sharp V DV H DH t‖≤bound t):
    Tendsto (fun m=>deformedAreaExcess tb R m sharp V DV H DH/m) (𝓝[>] (0:ℝ))
      (𝓝 ((1-(ang (front tb R))^5)/10)):=by
  rw [←actual_sharp_coefficient rp tp]
  exact controlled_deformed_response rp sharp_measurable MV MDV MH MDH (sharp_ae_cont rp) I dom
theorem true_deformation_stationary {tb R:ℝ} (rp:0<R) (tp:0≤tb) {V DV H DH bound:ℝ→ℝ}
    (MV:Measurable V) (MDV:Measurable DV) (MH:Measurable H) (MDH:Measurable DH)
    (I:IntegrableOn bound (Ioo (0:ℝ) 1))
    (dom:∀ᶠ m in 𝓝[>] (0:ℝ),∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ‖pathQuotient tb R m sharp V DV H DH t‖≤bound t):
    Tendsto (fun m=>(deformedAreaExcess tb R m sharp V DV H DH-areaExcess tb R m sharp)/m)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)):=by
  have J:=(true_sharp_deformed_response rp tp MV MDV MH MDH I dom).sub (quench_area_slope rp tp)
  rw [sub_self] at J
  apply J.congr'
  filter_upwards with m
  ring
#print axioms controlled_deformed_response
#print axioms sharp_ae_cont
#print axioms true_deformation_stationary
end AdS5CFT4.Gauge.Vaidya.Ball

