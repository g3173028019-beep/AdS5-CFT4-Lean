import AdS5CFT4.Gauge.STULongUVHatRowBase
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
theorem uv_hat_row_9(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 9=-t^(-uvHatWeight 9-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 9-(uvHatWeight 9:ℂ)*a 9:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,z,uvHatToStatic,uvToStatic,uvWeight,stateFields,zpow_neg]
  field_simp [tn] <;>ring
theorem uv_hat_row_10(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 10=-t^(-uvHatWeight 10-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 10-(uvHatWeight 10:ℂ)*a 10:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,zpow_neg]
  rw [AC.2.2 0]
  norm_num [stateFields]
  field_simp [tn] <;>ring
theorem uv_hat_row_11(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 11=-t^(-uvHatWeight 11-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 11-(uvHatWeight 11:ℂ)*a 11:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,z,uvHatToStatic,uvToStatic,uvWeight,stateFields,zpow_neg]
  field_simp [tn] <;>ring
theorem uv_hat_row_12(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 12=-t^(-uvHatWeight 12-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 12-(uvHatWeight 12:ℂ)*a 12:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,zpow_neg]
  rw [AC.2.2 1]
  norm_num [stateFields]
  field_simp [tn] <;>ring
theorem uv_hat_row_13(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 13=-t^(-uvHatWeight 13-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 13-(uvHatWeight 13:ℂ)*a 13:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,z,uvHatToStatic,uvToStatic,uvWeight,stateFields,zpow_neg]
  field_simp [tn] <;>ring
theorem uv_hat_row_14(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 14=-t^(-uvHatWeight 14-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 14-(uvHatWeight 14:ℂ)*a 14:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,zpow_neg]
  rw [AC.2.2 2]
  norm_num [stateFields]
  field_simp [tn] <;>ring
end AdS5CFT4.Gauge.STULongDual
