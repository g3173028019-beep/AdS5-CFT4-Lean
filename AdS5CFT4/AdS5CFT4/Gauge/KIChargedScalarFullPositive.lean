import AdS5CFT4.Gauge.KIChargedScalarFullLow
import AdS5CFT4.Gauge.KIChargedScalarFullHigh
/-! Complete positive numerator on the physical subextremal range.
Affineness in t after using d=1+A+mt permits the two exact endpoint
certificates, with 0≤t<1/6. The leading m^4 coefficient remains
strictly positive even at the artificial t=1/6 endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged.Full
open KICharged Real Set
set_option maxHeartbeats 3000000
theorem low_identity (m x a:ℝ):
    6*reduced (2*a) m 0 x =
      coefLow0 x a+m*coefLow1 x a+m^2*coefLow2 x a+
      m^3*coefLow3 x a+6*(2-2*a*x^2)^2*m^4:=by
  unfold reduced poly den coefLow0 coefLow1 coefLow2 coefLow3
  ring
theorem high_identity (m x a:ℝ):
    6*reduced (2*a) m (1/6) x =
      coefLow0 x a+m*coefHigh1 x a+m^2*coefHigh2 x a+
      m^3*coefHigh3 x a+(6-2*x)*(2-2*a*x^2)^2*m^4:=by
  unfold reduced poly den coefLow0 coefHigh1 coefHigh2 coefHigh3
  ring
theorem affine (A m t x:ℝ):
    reduced A m t x =
      (1-6*t)*reduced A m 0 x+(6*t)*reduced A m (1/6) x:=by
  unfold reduced poly den
  ring
theorem reduced_pos {A m t x:ℝ}(ha:0≤A)(ha':A<2)(hm:0<m)
    (ht:0≤t)(ht':6*t<1)(hx:0≤x)(hx':x<1):0<reduced A m t x:=by
  let a:=A/2
  have ah:0≤a:=by unfold a;positivity
  have ah':a≤1:=by unfold a;linarith
  have E:2*a=A:=by unfold a;ring
  have Q:0<2-2*a*x^2:=by
    rw [E]
    have X:x^2≤1:=(pow_lt_one₀ hx hx' (by norm_num)).le
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr X),ha']
  have c0:=coefLow0_nonneg hx hx'.le ah ah'
  have low:0<reduced A m 0 x:=by
    have L:=low_identity m x a
    rw [E] at L
    have N1:=coefLow1_nonneg hx hx'.le ah ah'
    have N2:=coefLow2_nonneg hx hx'.le ah ah'
    have N3:=coefLow3_nonneg hx hx'.le ah ah'
    have R:0<coefLow0 x a+m*coefLow1 x a+m^2*coefLow2 x a+
        m^3*coefLow3 x a+6*(2-2*a*x^2)^2*m^4:=by positivity
    rw [E] at R
    linarith
  have high:0<reduced A m (1/6) x:=by
    have L:=high_identity m x a
    rw [E] at L
    have N1:=coefHigh1_nonneg hx hx'.le ah ah'
    have N2:=coefHigh2_nonneg hx hx'.le ah ah'
    have N3:=coefHigh3_nonneg hx hx'.le ah ah'
    have Q2:0<6-2*x:=by linarith
    have R:0<coefLow0 x a+m*coefHigh1 x a+m^2*coefHigh2 x a+
        m^3*coefHigh3 x a+(6-2*x)*(2-2*a*x^2)^2*m^4:=by positivity
    rw [E] at R
    linarith
  rw [affine]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') low)
    (mul_nonneg (by positivity) high.le)
theorem physical_numerator (P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):
    0<poly (A P) P.d P.m (u^2):=by
  rw [exact_reduction]
  exact reduced_pos (A_nn P) hA P.hm P.ht (t_bound P hA)
      (sq_nonneg u) (pow_lt_one₀ hu.1.le hu.2 (by norm_num))
#print axioms physical_numerator
end AdS5CFT4.Gauge.KICharged.Full
