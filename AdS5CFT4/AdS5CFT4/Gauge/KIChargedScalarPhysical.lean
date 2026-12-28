import AdS5CFT4.Gauge.KIChargedScalarImproved
/-! Every physical pair (m,A), m>0 and A≥0, admits exactly
the positive KI root used above. No additional constraint on
the momentum or physical RN charge hides in Parameters. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged
open Real Set
def chargeD(m A:ℝ):ℝ:=(1+A+Real.sqrt ((1+A)^2+m*A))/2
theorem chargeD_pos {m A:ℝ}(hm:0<m)(hA:0≤A):0<chargeD m A:=by
  unfold chargeD
  have S:=Real.sqrt_nonneg ((1+A)^2+m*A)
  linarith
theorem chargeD_quadratic {m A:ℝ}(hm:0<m)(hA:0≤A):
    chargeD m A^2-(1+A)*chargeD m A=m*A/4:=by
  have N:0≤(1+A)^2+m*A:=by positivity
  unfold chargeD
  nlinarith only [Real.sq_sqrt N]
def actualParams(m A0:ℝ)(hm:0<m)(hA:0≤A0):Parameters where
  m:=m
  d:=chargeD m A0
  t:=A0/(4*chargeD m A0)
  hm:=hm
  hd:=chargeD_pos hm hA
  ht:=div_nonneg hA (by have D:=chargeD_pos hm hA;positivity)
  physical:=by
    have D:=chargeD_pos hm hA
    have Q:=chargeD_quadratic hm hA
    field_simp [D.ne']
    linarith only [Q]
theorem actual_A {m A0:ℝ}(hm:0<m)(hA:0≤A0):A (actualParams m A0 hm hA)=A0:=by
  have D:=chargeD_pos hm hA
  unfold A actualParams
  dsimp
  field_simp [D.ne']
theorem actual_C {m A0:ℝ}(hm:0<m)(hA:0≤A0):massC (actualParams m A0 hm hA)=1+A0:=by
  rw [C_eq,actual_A hm hA]
theorem actual_horizon_normalized {m A0:ℝ}(hm:0<m)(hA:0≤A0)(u:ℝ):
    black (actualParams m A0 hm hA) u=1-(1+A0)*u^4+A0*u^6:=by
  unfold black;rw [actual_A hm hA,actual_C hm hA]
#print axioms actualParams
#print axioms actual_horizon_normalized
end AdS5CFT4.Gauge.KICharged
