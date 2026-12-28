import AdS5CFT4.Gauge.MagneticPhotonResolvent
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Real cutoff radial integrals as genuinely bounded linear
functionals of the entire continuous radial profile. The only
unbounded pointwise majorant needed is the integrable logarithm
of the first compact endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticPhoton
open Complex Real MeasureTheory Filter Set
open BulkSound (S extn ext_cont)
open scoped Topology

def avg(W:S)(x:ℝ):ℂ:=(∫t in (0:ℝ)..x,extn W t)/(x:ℂ)
def tail(W:S)(x:ℝ):ℂ:=∫t in x..1,extn W t/(t:ℂ)
def invh(x:ℝ):ℝ:=(1-x^4)⁻¹

theorem avg_bound(W:S){x:ℝ}(xp:0<x):‖avg W x‖≤‖W‖:=by
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=x) (f:=extn W) (C:=‖W‖) (fun t _=>W.norm_coe_le_norm _)
  rw [avg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,div_le_iff₀ xp]
  simpa [abs_of_pos xp,mul_comm] using B

theorem tail_integrable(W:S){x:ℝ}(xp:0<x)(x1:x≤1):
    IntervalIntegrable (fun t=>extn W t/(t:ℂ)) volume x 1:=by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le x1] at ht
  exact ((ext_cont W).continuousAt.div continuous_ofReal.continuousAt
    (ofReal_ne_zero.mpr (xp.trans_le ht.1).ne')).continuousWithinAt

theorem tail_bound(W:S){x:ℝ}(xp:0<x)(x1:x≤1):‖tail W x‖≤‖W‖*|Real.log x|:=by
  have I:IntervalIntegrable (fun t:ℝ=>‖W‖*t⁻¹) volume x 1:=by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_inv₀.mono (by
      intro t ht;rw [uIcc_of_le x1] at ht;exact (xp.trans_le ht.1).ne'))
  have B:=intervalIntegral.norm_integral_le_of_norm_le (f:=fun t=>extn W t/(t:ℂ)) x1
    (.of_forall fun t (ht:t∈Ioc x 1)=>by
      have P:=xp.trans ht.1
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (W.norm_coe_le_norm _) (inv_nonneg.mpr P.le)) I
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos xp zero_lt_one,one_div,Real.log_inv] at B
  exact B.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (norm_nonneg _))

theorem avg_meas(W:S):Measurable (avg W):=
  (intervalIntegral.continuous_primitive (ext_cont W).intervalIntegrable 0).measurable.div continuous_ofReal.measurable
theorem tail_cont(W:S):ContinuousOn (tail W) (Ioc (0:ℝ) 1):=by
  intro x hx
  unfold tail
  have C:ContinuousAt (fun t=>extn W t/(t:ℂ)) x:=
    (ext_cont W).continuousAt.div continuous_ofReal.continuousAt (ofReal_ne_zero.mpr hx.1.ne')
  have M:Measurable (fun t=>extn W t/(t:ℂ)):=(ext_cont W).measurable.div continuous_ofReal.measurable
  exact (intervalIntegral.integral_hasDerivAt_left (tail_integrable W hx.1 hx.2)
    M.stronglyMeasurable.stronglyMeasurableAtFilter C).continuousAt.continuousWithinAt
theorem invh_bound {x:ℝ}(hx:x∈Ioc (0:ℝ) (1/2)):
    0 ≤ invh x ∧ invh x ≤ 2:=by
  have P:x^4≤(1/2:ℝ)^4:=pow_le_pow_left₀ hx.1.le hx.2 4
  have H:1/2≤1-x^4:=by nlinarith
  unfold invh
  exact ⟨inv_nonneg.mpr (by linarith),by rw [inv_le_comm₀ (by linarith) (by norm_num:0<(2:ℝ))];norm_num;linarith⟩

theorem kernel_integrable {a b:ℝ}{F:S→ℝ→ℂ}{major:ℝ→ℝ}
    (M:∀W,AEStronglyMeasurable (F W) (volume.restrict (Ioc a b)))
    (I:IntegrableOn major (Ioc a b))
    (B:∀W x,x∈Ioc a b→‖F W x‖≤‖W‖*major x)(W:S):
    IntegrableOn (F W) (Ioc a b):=
  (I.const_mul ‖W‖).mono' (M W) ((ae_restrict_mem measurableSet_Ioc).mono (fun x hx=>B W x hx))

def functional(a b:ℝ)(F:S→ℝ→ℂ)(major:ℝ→ℝ)
    (ab:a≤b)(M:∀W,AEStronglyMeasurable (F W) (volume.restrict (Ioc a b)))(I:IntegrableOn major (Ioc a b))
    (B:∀W x,x∈Ioc a b→‖F W x‖≤‖W‖*major x)
    (add:∀U V x,x∈Ioc a b→F (U+V) x=F U x+F V x)
    (smul:∀(c:ℂ) U x,x∈Ioc a b→F (c•U) x=c*F U x):S→L[ℂ]ℂ:=by
  have int(W:S):IntegrableOn (F W) (Ioc a b):=(I.const_mul ‖W‖).mono'
    (M W) ((ae_restrict_mem measurableSet_Ioc).mono (fun x hx=>B W x hx))
  exact LinearMap.mkContinuous
    { toFun:=fun W=> ∫x in Ioc a b,F W x
      map_add':=by
        intro U V;rw [←integral_add (int U) (int V)]
        exact setIntegral_congr_fun measurableSet_Ioc (add U V)
      map_smul':=by
        intro c U;change (∫x in Ioc a b,F (c•U) x)=c*∫x in Ioc a b,F U x
        rw [←integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc (smul c U) }
    (∫x in Ioc a b,major x) (by
      intro W
      change ‖∫x in Ioc a b,F W x‖≤(∫x in Ioc a b,major x)*‖W‖
      apply (norm_integral_le_integral_norm _).trans
      rw [mul_comm,←integral_const_mul]
      exact integral_mono_ae (int W).norm (I.const_mul _) ((ae_restrict_mem measurableSet_Ioc).mono (fun x hx=>B W x hx)))

#print axioms avg_bound
#print axioms tail_bound
#print axioms functional
end AdS5CFT4.Gauge.MagneticPhoton
