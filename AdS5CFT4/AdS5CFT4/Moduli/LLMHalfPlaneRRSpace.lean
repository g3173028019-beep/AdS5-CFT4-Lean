import AdS5CFT4.Moduli.LLMHalfPlaneRRJets
/-! Cancellation of the original spatial RR two-form components
by the actual LLM gauge and flat three-dimensional Hodge terms.
Orientation dx1∧dx2∧dy; all expressions are actual jets established
in the preceding module. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real

theorem plus_gauge_x {y:ℝ}(yp:0<y)(x:ℝ):
    plusGaugeD x y 1 0=U x y^2*(distance x y+W x y)/(8*distance x y^3):=by
  have d:=distance_pos yp x
  unfold plusGaugeD directionD U W
  field_simp [d.ne'] <;>ring
theorem minus_gauge_x {y:ℝ}(yp:0<y)(x:ℝ):
    minusGaugeD x y 1 0= -W x y^2*(distance x y+U x y)/(8*distance x y^3):=by
  have d:=distance_pos yp x
  unfold minusGaugeD directionD U W
  field_simp [d.ne'] <;>ring
theorem plus_gauge_y {y:ℝ}(yp:0<y)(x:ℝ):
    plusGaugeD x y 0 1=y^3/(8*distance x y^3):=by
  have d:=distance_pos yp x
  unfold plusGaugeD directionD U
  field_simp [d.ne']
  nlinarith [congrArg (fun t:ℝ=>y*t) (distance_sq x y)]
theorem minus_gauge_y {y:ℝ}(yp:0<y)(x:ℝ):
    minusGaugeD x y 0 1=y^3/(8*distance x y^3):=by
  have d:=distance_pos yp x
  unfold minusGaugeD directionD W
  field_simp [d.ne']
  nlinarith [congrArg (fun t:ℝ=>y*t) (distance_sq x y)]

theorem plus_source_x {y:ℝ}(yp:0<y)(x:ℝ):
    plusSourceD x y 1 0=1/(2*distance x y^3):=by
  have d:=distance_pos yp x
  have w:=W_pos yp x
  unfold plusSourceD directionD W
  field_simp [d.ne',show distance x y-x≠0 from w.ne'] <;>ring
theorem minus_source_x {y:ℝ}(yp:0<y)(x:ℝ):
    minusSourceD x y 1 0=1/(2*distance x y^3):=by
  have d:=distance_pos yp x
  have u:=U_pos yp x
  unfold minusSourceD directionD U
  field_simp [d.ne',show distance x y+x≠0 from u.ne'] <;>ring
theorem plus_source_y {y:ℝ}(yp:0<y)(x:ℝ):
    plusSourceD x y 0 1= -y*(distance x y+W x y)/(2*distance x y^3*W x y^2):=by
  have d:=distance_pos yp x
  have w:=W_pos yp x
  unfold plusSourceD directionD
  field_simp [d.ne',w.ne'] <;>ring
theorem minus_source_y {y:ℝ}(yp:0<y)(x:ℝ):
    minusSourceD x y 0 1=y*(distance x y+U x y)/(2*distance x y^3*U x y^2):=by
  have d:=distance_pos yp x
  have u:=U_pos yp x
  unfold minusSourceD directionD
  field_simp [d.ne',u.ne'] <;>ring

def plusSpatial12(x y:ℝ):ℝ:=-plusGaugeD x y 1 0-y^3/4*plusSourceD x y 0 1
def plusSpatial1y(x y:ℝ):ℝ:=-plusGaugeD x y 0 1+y^3/4*plusSourceD x y 1 0
def minusSpatial12(x y:ℝ):ℝ:=-minusGaugeD x y 1 0-y^3/4*minusSourceD x y 0 1
def minusSpatial1y(x y:ℝ):ℝ:=-minusGaugeD x y 0 1+y^3/4*minusSourceD x y 1 0

/-- The dx₂∧dy component is also zero: the actual fields are
independent of x₁ and V₂=0. The other two independent spatial
components cancel, not individually zero before the sum. -/
theorem spatial_cancellation {y:ℝ}(yp:0<y)(x:ℝ):
    plusSpatial12 x y=0 ∧ plusSpatial1y x y=0 ∧
    minusSpatial12 x y=0 ∧ minusSpatial1y x y=0:=by
  have d:=distance_pos yp x
  have u:=U_pos yp x
  have w:=W_pos yp x
  have S:y^4=U x y^2*W x y^2:=by rw [←mul_pow,UW];ring
  unfold plusSpatial12 plusSpatial1y minusSpatial12 minusSpatial1y
  rw [plus_gauge_x yp,plus_gauge_y yp,minus_gauge_x yp,minus_gauge_y yp,
    plus_source_y yp,plus_source_x yp,minus_source_y yp,minus_source_x yp]
  refine ⟨?_,?_,?_,?_⟩
  · calc _=-(U x y)^2*(distance x y+W x y)/(8*distance x y^3)+
           y^4*(distance x y+W x y)/(8*distance x y^3*W x y^2):=by ring
         _=_:=by rw [S];field_simp [d.ne',w.ne'] <;>ring
  · ring
  · calc _=W x y^2*(distance x y+U x y)/(8*distance x y^3)-
           y^4*(distance x y+U x y)/(8*distance x y^3*U x y^2):=by ring
         _=_:=by rw [S];field_simp [d.ne',u.ne'] <;>ring
  · ring

#print axioms spatial_cancellation
end AdS5CFT4.Moduli.LLM.HalfPlane
