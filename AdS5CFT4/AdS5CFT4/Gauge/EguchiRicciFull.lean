import AdS5CFT4.Gauge.EguchiRicciTime
import AdS5CFT4.Gauge.EguchiRicciHorizontalOne
import AdS5CFT4.Gauge.EguchiRicciHorizontalTwo
import AdS5CFT4.Gauge.EguchiRicciFiber
import AdS5CFT4.Gauge.EguchiRicciRadial
noncomputable section
namespace AdS5CFT4.Gauge.Eguchi
theorem actual_Ricci(q dq:Ix→ℝ)(u v du dv:ℝ)(a b:Ix):
    ric q dq u v du dv a b=if a=b then diagRic q dq u v a else 0:=by
  fin_cases a
  · exact actual_ricci_time q dq u v du dv b
  · exact actual_ricci_horizontalone q dq u v du dv b
  · exact actual_ricci_horizontaltwo q dq u v du dv b
  · exact actual_ricci_fiber q dq u v du dv b
  · exact actual_ricci_radial q dq u v du dv b
#print axioms actual_Ricci
end AdS5CFT4.Gauge.Eguchi
