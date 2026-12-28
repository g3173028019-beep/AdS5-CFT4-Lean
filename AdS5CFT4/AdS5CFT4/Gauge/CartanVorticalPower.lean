import AdS5CFT4.Gauge.CartanChiralProbe
import AdS5CFT4.Gauge.CartanVorticalResponse
/-! Explicit weak-charge order counting in the original diagonal
Cartan kinetic sources and alternating CS forms. The two background
electric fields are each O(η), and the absent third current is
O(η²ω). Metric/scalar backreaction from this third current begins
at O(η⁴ω²); multiplying it by O(η²) background coefficient
changes cannot affect the O(η²ω) Maxwell response. This does not
establish the full coupled rotating STU solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open AdS5CFT4.Gauge.CartanChiral
def addForm (F G:Two):Two:=fun i j=>F i j+G i j
theorem wedge_bilinear (a b c d:ℝ)(F G J K:Two)(i:Idx):
    wedgeSlots (addForm (scaleForm a F) (scaleForm b J))
      (addForm (scaleForm c G) (scaleForm d K)) i=
      a*c*wedgeSlots F G i+a*d*wedgeSlots F K i+
        b*c*wedgeSlots J G i+b*d*wedgeSlots J K i:=by
  fin_cases i <;>norm_num [wedgeSlots,wedge4,scaleForm,addForm] <;>ring
theorem leading_CS_orders (η:ℝ)(F G J K:Two)(i:Idx):
    wedgeSlots (addForm (scaleForm η F) (scaleForm (η^3) J))
      (addForm (scaleForm η G) (scaleForm (η^3) K)) i=
        η^2*wedgeSlots F G i+
        η^4*(wedgeSlots F K i+wedgeSlots J G i)+η^6*wedgeSlots J K i:=by
  rw [wedge_bilinear]
  ring
theorem absent_stress_order (U V W χ η ω:ℝ)(F:Two)(i j:Idx):
    stressSource U V W χ (scaleForm (η^2*ω) F) i j=
      η^4*ω^2*stressSource U V W χ F i j:=by
  rw [stressSource_scale]
  ring
theorem absent_scalar_order (U V W χ η ω:ℝ)(F:Two):
    originalMaxwell U V W χ (scaleForm (η^2*ω) F)=η^4*ω^2*originalMaxwell U V W χ F:=by
  rw [Maxwell_scale]
  ring
theorem kinetic_change_order (η ω K K₂ p:ℝ):
    (K+η^2*K₂)*(η^2*ω*p)=η^2*ω*K*p+η^4*ω*K₂*p:=by ring
theorem rotation_change_order (η ω K K₁ p:ℝ):
    (K+ω*K₁)*(η^2*ω*p)=η^2*ω*K*p+η^2*ω^2*K₁*p:=by ring
#print axioms leading_CS_orders
#print axioms absent_scalar_order
#print axioms absent_stress_order
end AdS5CFT4.Gauge.CartanVortical
