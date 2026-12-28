import AdS5CFT4.Gauge.MagneticWaveOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Undoing the compact magnetic kernel
These changes of variable use proper interval integrals. In particular
there is no division by the frequency; the static solution is included. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open ShearVolterra MeasureTheory Set
open scoped Topology Interval
def valAt (X:Space) (x:ℝ):=X (clip x)
def weightAt (X:Space) (x:ℝ):=valAt X x/(x:ℂ)^3
theorem valCont (X:Space):Continuous (valAt X):=X.continuous.comp clipC
theorem weightCont (X:Space) {x:ℝ} (hx:0<x):ContinuousAt (weightAt X) x:=
  (valCont X).continuousAt.div (Complex.continuous_ofReal.pow 3).continuousAt (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'))
theorem weightInt (X:Space) {x:ℝ} (hx:0<x) (le:x≤1):IntervalIntegrable (weightAt X) volume x 1:=by
  apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le le] at ht;exact (weightCont X (hx.trans_le ht.1)).continuousWithinAt
private theorem sample_eq (x:Seg) (t:ℝ) (h:t∈uIcc (0:ℝ) 1):
    y x t=(x:ℝ)+(1-x)*t ∧ clip (y x t)=sample x t:=by
  rw [uIcc_of_le zero_le_one] at h
  exact ⟨by simp [y,clip,projIcc_of_mem zero_le_one h],projIcc_of_mem zero_le_one (sample x t).property⟩
theorem avg_frame (X:Space) (x:Seg):((1-(x:ℝ):ℝ):ℂ)*avg X x=∫t in (x:ℝ)..1,valAt X t:=by
  have eq (t:ℝ) (h:t∈uIcc (0:ℝ) 1):X (sample x t)=valAt X ((x:ℝ)+(1-x)*t):=by
    obtain ⟨a,b⟩:=sample_eq x t h;rw [←a,valAt,b]
  change _*(∫t in (0:ℝ)..1,X (sample x t))=_
  rw [intervalIntegral.integral_congr eq,←Complex.real_smul,intervalIntegral.smul_integral_comp_add_mul]
  simp
theorem neutral_frame (X:Space) (x:Seg) (hx:0<(x:ℝ)):
    ((1-(x:ℝ):ℝ):ℂ)*neutral X x=(∫t in (x:ℝ)..1,valAt X t)+((x:ℝ):ℂ)^3*∫t in (x:ℝ)..1,weightAt X t:=by
  let J:=fun t:ℝ=>valAt X t+((x:ℝ):ℂ)^3*weightAt X t
  have eq (t:ℝ) (ht:t∈uIcc (0:ℝ) 1):integrand X x t=J ((x:ℝ)+(1-x)*t):=by
    obtain ⟨a,b⟩:=sample_eq x t ht;rw [←a];simp only [J,integrand,wgt,weightAt,valAt,b,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_div];ring
  have T:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) J (1-(x:ℝ)) (x:ℝ)
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel] at T
  change _*integralOp X x=_
  rw [integralOp,intervalIntegral.integral_congr eq,←Complex.real_smul,T]
  exact (intervalIntegral.integral_add ((valCont X).intervalIntegrable ..) ((weightInt X hx x.property.2).const_mul _)).trans (by rw [intervalIntegral.integral_const_mul])
theorem kernel_frame (M I X:Space) (x:Seg) (hx:0<(x:ℝ)):
    ((1-(x:ℝ):ℝ):ℂ)*kernel M I X x=(∫t in (x:ℝ)..1,valAt X t)+I x*((x:ℝ):ℂ)^3*∫t in (x:ℝ)..1,weightAt (M*X) t:=by
  change _*(avg X x+I x*(neutral (M*X) x-avg (M*X) x))=_
  linear_combination (avg_frame X x)+I x*(neutral_frame (M*X) x hx)-I x*(avg_frame (M*X) x)
#print axioms kernel_frame
end AdS5CFT4.Gauge.MagneticShear.Compact
