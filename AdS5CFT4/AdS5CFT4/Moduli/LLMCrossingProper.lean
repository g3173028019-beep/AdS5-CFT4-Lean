import AdS5CFT4.Moduli.LLMCrossingCurvature
/-! The measured curvature divergence in a genuine proper axial
coordinate, not a coordinate-dependent inverse-height statement.
The base time/radial restriction has Rindler form but the *ambient*
mixed sphere curvature remains singular. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Crossing
open Real Set MeasureTheory Mixed Matrix Filter
open scoped Matrix Interval Topology BigOperators

def heightFromProper(ρ:ℝ):ℝ:=ρ^2/2
theorem height_jet(ρ:ℝ):HasDerivAt heightFromProper ρ ρ:=by
  apply (((hasDerivAt_id' ρ).fun_pow 2).div_const 2).congr_deriv
  norm_num <;>ring

def axisVel(ρ dt dr:ℝ):Fin 4→ℝ:=![dt,0,0,ρ*dr]
def axisPair(ρ dt dr DT DR:ℝ):ℝ:=
  ∑i:Fin 4,∑j:Fin 4,chartBase (point (heightFromProper ρ)) i j*(axisVel ρ dt dr i)*(axisVel ρ DT DR j)

/-- Actual physical radial and temporal tangent pair. The proper
radial chart is defined by the literal y=ρ²/2 coordinate jet. -/
theorem axis_metric {ρ:ℝ}(hp:0<ρ)(dt dr DT DR:ℝ):
    axisPair ρ dt dr DT DR= -ρ^2*dt*DT+dr*DR:=by
  have yp:0<heightFromProper ρ:=by unfold heightFromProper;positivity
  unfold axisPair
  rw [actual_center_base yp]
  simp [Matrix.diagonal,axisVel,Fin.sum_univ_four,heightFromProper]
  field_simp [hp.ne'] <;>ring

theorem measured_curvature {ρ:ℝ}(hp:0<ρ)(i j:Fin 3):
    curvature (heightFromProper ρ) i j= -1/ρ^2:=by
  have yp:0<heightFromProper ρ:=by unfold heightFromProper;positivity
  rw [actual_section yp]
  unfold heightFromProper
  ring

theorem sphere_radius_squared {ρ:ℝ}(hp:0<ρ):
    chart.P (point (heightFromProper ρ))=ρ^2/2 ∧
    chart.M (point (heightFromProper ρ))=ρ^2/2:=
  actual_sphere_warps (by unfold heightFromProper;positivity)

theorem proper_length {a b:ℝ}(ap:0<a)(ab:a≤b):
    (∫ρ in a..b,sqrt (axisPair ρ 0 1 0 1))=b-a:=by
  have e:(∫ρ in a..b,sqrt (axisPair ρ 0 1 0 1))=∫ρ in a..b,(1:ℝ):=by
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le ab] at hρ
    change sqrt (axisPair ρ 0 1 0 1)=1
    rw [axis_metric (ap.trans_le hρ.1)]
    norm_num
  rw [e,intervalIntegral.integral_const]
  simp

/-- Completing the radial length to the singular endpoint produces a
finite number, while its mixed sectional curvature diverges. The
axial time translation norm tends to zero (no horizon classification). -/
theorem singular_endpoint {b:ℝ}(bp:0<b):
    Tendsto (fun a=>∫ρ in a..b,sqrt (axisPair ρ 0 1 0 1)) (𝓝[>] 0) (𝓝 b) ∧
    ∀ρ:ℝ,0<ρ→axisPair ρ 1 0 1 0= -ρ^2:=by
  refine ⟨?_,?_⟩
  · have L:Tendsto (fun a:ℝ=>b-a) (𝓝[>] 0) (𝓝 b):=by
      simpa using (show Tendsto (fun a:ℝ=>a) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_sub b
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      (Iio_mem_nhds bp : Iio b ∈ 𝓝 (0:ℝ)) |> nhdsWithin_le_nhds] with a A B
    exact (proper_length A B.le).symm
  · intro ρ h
    rw [axis_metric h]
    ring

#print axioms axis_metric
#print axioms measured_curvature
#print axioms proper_length
#print axioms singular_endpoint
end AdS5CFT4.Moduli.LLM.Crossing
