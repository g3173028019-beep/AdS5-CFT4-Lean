import AdS5CFT4.Gauge.STULongUVHatRowBase
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
theorem uv_hat_row_5(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 5=-t^(-uvHatWeight 5-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 5-(uvHatWeight 5:ℂ)*a 5:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,z,uvHatToStatic,uvToStatic,uvWeight,stateFields,zpow_neg]
  field_simp [tn] <;>ring
theorem uv_hat_row_6(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 6=-t^(-uvHatWeight 6-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 6-(uvHatWeight 6:ℂ)*a 6:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,zpow_neg]
  rw [AC.2.1 0]
  norm_num [stateFields]
  field_simp [tn] <;>ring
theorem uv_hat_row_7(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 7=-t^(-uvHatWeight 7-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 7-(uvHatWeight 7:ℂ)*a 7:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,z,uvHatToStatic,uvToStatic,uvWeight,stateFields,zpow_neg]
  field_simp [tn] <;>ring
theorem uv_hat_row_8(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 8=-t^(-uvHatWeight 8-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 8-(uvHatWeight 8:ℂ)*a 8:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,zpow_neg]
  rw [AC.2.1 1]
  norm_num [stateFields]
  field_simp [tn] <;>ring
end AdS5CFT4.Gauge.STULongDual
