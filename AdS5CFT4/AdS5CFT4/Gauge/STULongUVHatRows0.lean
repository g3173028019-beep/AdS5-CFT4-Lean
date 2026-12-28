import AdS5CFT4.Gauge.STULongUVHatRowBase
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
theorem uv_hat_row_0(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 0=-t^(-uvHatWeight 0-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 0-(uvHatWeight 0:ℂ)*a 0:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight]
  rw [←E0,div_eq_mul_inv,mul_comm]
theorem uv_hat_row_1(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 1=-t^(-uvHatWeight 1-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 1-(uvHatWeight 1:ℂ)*a 1:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight]
  rw [E1];ring
theorem uv_hat_row_2(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 2=-t^(-uvHatWeight 2-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 2-(uvHatWeight 2:ℂ)*a 2:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight]
  rw [←E2,div_eq_mul_inv,mul_comm]
theorem uv_hat_row_3(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 3=-t^(-uvHatWeight 3-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 3-(uvHatWeight 3:ℂ)*a 3:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,z,uvHatToStatic,uvToStatic,uvWeight,stateFields,zpow_neg]
  field_simp [tn] <;>ring
theorem uv_hat_row_4(M:Base)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(J:HorCoeff)(t s k:ℂ)(tn:t≠0)
    (a:State15)(d e:TripleC)(E0:d.u/t=t^2*e.u)(E1:t^5*d.v=6*a 1+t^2*e.v)(E2:d.w/t=t^2*e.w)
    (AC: bAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L=t^4*uvHatBAccel J t (stateFields s k a) e∧
      (∀i:N,xAccelPoint M P (stateFields s k (uvHatToStatic t a)) d L i=t^4*uvHatXAccel J t (stateFields s k a) e i)∧
      ∀i:N,axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i=t^2*uvHatQAccel J t (stateFields s k a) i)
    :
    uvHatWithD J t s k a e 4=-t^(-uvHatWeight 4-1)*rhsWithMetric M P L Lq s k (uvHatToStatic t a) d 4-(uvHatWeight 4:ℂ)*a 4:=by
  let z:=uvHatToStatic t a
  norm_num [uvHatWithD,rhsWithMetric,uvHatWeight,zpow_neg]
  rw [AC.1]
  norm_num [stateFields]
  field_simp [tn] <;>ring
end AdS5CFT4.Gauge.STULongDual
