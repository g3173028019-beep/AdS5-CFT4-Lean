import AdS5CFT4.Gauge.MagneticWeakPeriod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # No derivative or endpoint exchange for a controlled family of actual branes
The branch is a sequence of genuine nonlinear Einstein exteriors.
We require pointwise neutral geometry and a uniform positive lower shape
factor / upper current factor, not an O(B²) expansion or output transport
coefficient. Two actual dominated-convergence arguments control the IR and UV. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.WeakB
open MagneticHot MagneticGas MeasureTheory Set Filter Real
open scoped Topology Interval
structure Branch (H:ℝ) where
  field:ℕ→ℝ
  state:∀n,State H (field n)
  small:Tendsto field atTop (𝓝 0)
  finite:∀n,field n≠0
  lower:ℝ
  positive:0<lower
  upper:ℝ
  boundedA:∀n t,0<t→lower≤relA (state n) t
  boundedC:∀n t,0≤t→|C (state n) t|≤upper
  neutralA:∀t,0<t→Tendsto (fun n=>relA (state n) t) atTop (𝓝 1)
  neutralC:∀t,0<t→Tendsto (fun n=>C (state n) t) atTop (𝓝 1)
theorem avg_lim {H t:ℝ} (F:Branch H) (p:0<t):
    Tendsto (fun n=>avgC (F.state n) t) atTop (𝓝 1):=by
  have E:Tendsto (fun n=>∫v in (0:ℝ)..t,sampleC (F.state n) v) atTop (𝓝 (∫_ in (0:ℝ)..t,(1:ℝ))):=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>F.upper)
      (Eventually.of_forall fun n=>(cC (F.state n)).aestronglyMeasurable)
      (Eventually.of_forall fun n=>Eventually.of_forall fun v _=>F.boundedC n (max 0 v) (le_max_left ..)) intervalIntegrable_const
    apply Eventually.of_forall;intro v hv;rw [uIoc_of_le p.le] at hv
    simpa only [sampleC,max_eq_right hv.1.le] using F.neutralC v hv.1
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at E
  have D:=E.div_const t;rw [div_self p.ne'] at D;exact D
theorem avg_bound {H t:ℝ} (F:Branch H) (n:ℕ) (p:0<t):avgC (F.state n) t≤F.upper:=by
  apply (div_le_iff₀ p).mpr
  have D:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=t) (f:=sampleC (F.state n)) (fun v _=>F.boundedC n (max 0 v) (le_max_left ..))
  rw [sub_zero,abs_of_pos p] at D;exact (le_abs_self _).trans D
theorem period_lim {H:ℝ} (F:Branch H) (h:0<H):
    Tendsto (fun n=>∫t in Ioi 0,density (F.state n) t) atTop (𝓝 (π^2/6)):=by
  rw [←MagneticGas.bose_integral]
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (bound:=fun t=>(F.upper/F.lower)*bose1 t)
    (fun n=>(densityCont (F.state n) h).aestronglyMeasurable measurableSet_Ioi)
  · have I:IntegrableOn bose1 (Ioi 0):=Integrable.of_integral_ne_zero (by rw [MagneticGas.bose_integral];positivity)
    exact I.const_mul _
  · intro n;apply (ae_restrict_iff' measurableSet_Ioi).mpr;filter_upwards with t (p:0<t)
    rw [Real.norm_of_nonneg (densityPos (F.state n) h p)];unfold density
    have D:avgC (F.state n) t/relA (F.state n) t≤F.upper/F.lower:=div_le_div₀
      ((avgNonneg (F.state n) h p).trans (avg_bound F n p)) (avg_bound F n p) F.positive (F.boundedA n t p)
    have b:0≤bose1 t:=div_nonneg p.le (sub_pos.mpr (one_lt_exp_iff.mpr p)).le
    calc
      _=avgC (F.state n) t/relA (F.state n) t*bose1 t:=by ring
      _≤_:=mul_le_mul_of_nonneg_right D b
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr;filter_upwards with t (p:0<t)
    have E:=((avg_lim F p).const_mul (bose1 t)).div (F.neutralA t p) one_ne_zero
    simpa only [mul_one,div_one] using! E
theorem height_coefficient {H:ℝ} (F:Branch H) (h:0<H):
    Tendsto (fun n=>(yUV (F.state n)-yIR (F.state n))/(F.field n)^2) atTop (𝓝 (π^2/(192*H^4))):=by
  have E:=(period_lim F h).div_const (32*H^4)
  have eq:(π^2/6)/(32*H^4)=π^2/(192*H^4):=by ring
  rw [eq] at E;apply E.congr';filter_upwards with n;rw [exact_period (F.state n) h];field_simp [F.finite n,h.ne'] <;>ring
#print axioms period_lim
#print axioms height_coefficient
end AdS5CFT4.Gauge.MagneticShear.WeakB
