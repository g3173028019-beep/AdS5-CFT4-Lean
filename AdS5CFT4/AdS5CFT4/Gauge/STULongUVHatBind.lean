import AdS5CFT4.Gauge.STULongUVHatRows0
import AdS5CFT4.Gauge.STULongUVHatRows1
import AdS5CFT4.Gauge.STULongUVHatRows2
import AdS5CFT4.Gauge.STULongUVHatBackground
import AdS5CFT4.Gauge.STULongComplexFrequency
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
theorem uv_hat_rhs_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k A G:ℂ)(tn:t≠0)
    (nd:conDet M B s (Complex.I*k)≠0)(a:State15)
    (ha:(uvFromStatic M B P L Lq t).α=6+t^2*A)(hg:(uvFromStatic M B P L Lq t).γ=6+t^2*G)(i:Fin 15):
    uvHatRHS (uvFromStatic M B P L Lq t) A G t s k a i=
      -t^(-uvHatWeight i-1)*stateRHS M B P L Lq s k (uvHatToStatic t a) i-(uvHatWeight i:ℂ)*a i:=by
  let J:=uvFromStatic M B P L Lq t
  let z:=uvHatToStatic t a
  let d:=metricAtState M B P s k z
  let e:=uvHatMetric J A G t s k a
  have H:=uv_hat_metric_actual M B P L Lq t s k A G tn nd a ha hg
  have E0:=congrArg TripleC.u H
  have E1:=congrArg TripleC.v H
  have E2:=congrArg TripleC.w H
  change d.u/t=t^2*e.u at E0
  change t^5*d.v=6*a 1+t^2*e.v at E1
  change d.w/t=t^2*e.w at E2
  have AC:=uv_hat_acc_actual M B P L Lq t s k A G tn nd a ha hg
  rw [rhs_read,uv_hat_with_d_read]
  fin_cases i
  · exact uv_hat_row_0 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_1 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_2 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_3 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_4 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_5 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_6 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_7 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_8 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_9 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_10 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_11 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_12 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_13 M P L Lq J t s k tn a d e E0 E1 E2 AC
  · exact uv_hat_row_14 M P L Lq J t s k tn a d e E0 E1 E2 AC
#print axioms uv_hat_rhs_actual
end AdS5CFT4.Gauge.STULongDual
