import AdS5CFT4.Moduli.LLMHalfPlaneRRBase
/-! Genuine derivative jets of the original LLM gauge and Hodge
scalar pieces on the physical half-plane, before cancellation of
spatial two-form components. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real Filter Set
open scoped Topology

def plusGaugeD(x y a b:ℝ):ℝ:=
  2*U x y*(directionD x y a b+a)/(8*distance x y)-
    U x y^2*directionD x y a b/(8*distance x y^2)
def minusGaugeD(x y a b:ℝ):ℝ:=
  2*W x y*(directionD x y a b-a)/(8*distance x y)-
    W x y^2*directionD x y a b/(8*distance x y^2)
def plusSourceD(x y a b:ℝ):ℝ:=
  -(directionD x y a b*W x y+distance x y*(directionD x y a b-a))/(2*distance x y^2*W x y^2)
def minusSourceD(x y a b:ℝ):ℝ:=
  (directionD x y a b*U x y+distance x y*(directionD x y a b+a))/(2*distance x y^2*U x y^2)

theorem U_direction {x y:ℝ}(yp:0<y)(a b:ℝ):
    HasDerivAt (fun t=>U (x+t*a) (y+t*b)) (directionD x y a b+a) 0:=by
  have X:HasDerivAt (fun t:ℝ=>x+t*a) a 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add x
  exact (distance_direction (x:=x) yp a b).fun_add X

theorem W_direction {x y:ℝ}(yp:0<y)(a b:ℝ):
    HasDerivAt (fun t=>W (x+t*a) (y+t*b)) (directionD x y a b-a) 0:=by
  have X:HasDerivAt (fun t:ℝ=>x+t*a) a 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add x
  exact (distance_direction (x:=x) yp a b).fun_sub X

theorem plus_gauge_jet {x y:ℝ}(yp:0<y)(a b:ℝ):
    HasDerivAt (fun t=>plusGauge (x+t*a) (y+t*b)) (plusGaugeD x y a b) 0:=by
  have d:=distance_pos yp x
  have h0:8*distance (x+0*a) (y+0*b)≠0:=by simpa using (mul_pos (by norm_num:0<(8:ℝ)) d).ne'
  have J:=((U_direction (x:=x) yp a b).pow 2).fun_div ((distance_direction (x:=x) yp a b).const_mul 8) h0
  have K:HasDerivAt (fun t=>U (x+t*a) (y+t*b)^2/(8*distance (x+t*a) (y+t*b))) (plusGaugeD x y a b) 0:=by
    apply J.congr_deriv
    unfold plusGaugeD
    simp only [zero_mul,add_zero,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [d.ne'] <;>ring
  apply K.congr_of_eventuallyEq
  have C:ContinuousAt (fun t:ℝ=>y+t*b) 0:=by fun_prop
  filter_upwards [continuousAt_const.eventually_lt C (by simpa using yp)] with t T
  exact (actual_gauges T (x+t*a)).1

theorem minus_gauge_jet {x y:ℝ}(yp:0<y)(a b:ℝ):
    HasDerivAt (fun t=>minusGauge (x+t*a) (y+t*b)) (minusGaugeD x y a b) 0:=by
  have d:=distance_pos yp x
  have h0:8*distance (x+0*a) (y+0*b)≠0:=by simpa using (mul_pos (by norm_num:0<(8:ℝ)) d).ne'
  have J:=((W_direction (x:=x) yp a b).pow 2).fun_div ((distance_direction (x:=x) yp a b).const_mul 8) h0
  have K:HasDerivAt (fun t=>W (x+t*a) (y+t*b)^2/(8*distance (x+t*a) (y+t*b))) (minusGaugeD x y a b) 0:=by
    apply J.congr_deriv
    unfold minusGaugeD
    simp only [zero_mul,add_zero,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [d.ne'] <;>ring
  apply K.congr_of_eventuallyEq
  have C:ContinuousAt (fun t:ℝ=>y+t*b) 0:=by fun_prop
  filter_upwards [continuousAt_const.eventually_lt C (by simpa using yp)] with t T
  exact (actual_gauges T (x+t*a)).2

theorem plus_source_jet {x y:ℝ}(yp:0<y)(a b:ℝ):
    HasDerivAt (fun t=>plusSource (x+t*a) (y+t*b)) (plusSourceD x y a b) 0:=by
  have d:=distance_pos yp x
  have Wp:=W_pos yp x
  have h0:2*distance (x+0*a) (y+0*b)*W (x+0*a) (y+0*b)≠0:=by simpa using (mul_pos (mul_pos zero_lt_two d) Wp).ne'
  have J:= (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div
    (((distance_direction (x:=x) yp a b).const_mul 2).fun_mul (W_direction (x:=x) yp a b)) h0
  have K:HasDerivAt (fun t=>1/(2*distance (x+t*a) (y+t*b)*W (x+t*a) (y+t*b))) (plusSourceD x y a b) 0:=by
    apply J.congr_deriv
    unfold plusSourceD
    simp only [zero_mul,add_zero,sub_zero,one_mul,zero_sub]
    field_simp [d.ne',Wp.ne'] <;>ring
  apply K.congr_of_eventuallyEq
  have C:ContinuousAt (fun t:ℝ=>y+t*b) 0:=by fun_prop
  filter_upwards [continuousAt_const.eventually_lt C (by simpa using yp)] with t T
  exact (actual_sources T (x+t*a)).1

theorem minus_source_jet {x y:ℝ}(yp:0<y)(a b:ℝ):
    HasDerivAt (fun t=>minusSource (x+t*a) (y+t*b)) (minusSourceD x y a b) 0:=by
  have d:=distance_pos yp x
  have Up:=U_pos yp x
  have h0:2*distance (x+0*a) (y+0*b)*U (x+0*a) (y+0*b)≠0:=by simpa using (mul_pos (mul_pos zero_lt_two d) Up).ne'
  have J:= (hasDerivAt_const (0:ℝ) (-1:ℝ)).fun_div
    (((distance_direction (x:=x) yp a b).const_mul 2).fun_mul (U_direction (x:=x) yp a b)) h0
  have K:HasDerivAt (fun t=>(-1)/(2*distance (x+t*a) (y+t*b)*U (x+t*a) (y+t*b))) (minusSourceD x y a b) 0:=by
    apply J.congr_deriv
    unfold minusSourceD
    simp only [zero_mul,add_zero,sub_zero,one_mul,zero_sub]
    field_simp [d.ne',Up.ne'] <;>ring
  apply K.congr_of_eventuallyEq
  have C:ContinuousAt (fun t:ℝ=>y+t*b) 0:=by fun_prop
  filter_upwards [continuousAt_const.eventually_lt C (by simpa using yp)] with t T
  exact (actual_sources T (x+t*a)).2

#print axioms plus_gauge_jet
#print axioms minus_gauge_jet
#print axioms plus_source_jet
#print axioms minus_source_jet
end AdS5CFT4.Moduli.LLM.HalfPlane
