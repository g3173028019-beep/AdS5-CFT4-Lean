import AdS5CFT4.Gauge.JanusTauJumpOnto
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-! Genuine central null ray of the AdS4-sliced Janus family.
In global AdS4, center spatial metric jets give unit time lapse;
the actual two-dimensional restriction is
lapse(x)^2 dx²−e^{2A(x)}dt². Positive null speed dt/dx is
lapse e^(−A). The physical endpoints are the two asymptotic
boundary centers, not an artificial finite interval. This is a
selected central ray, not a global fastest-route theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real Set Filter MeasureTheory
open scoped Topology Interval
def opticalSpeed(B:Branch)(x:ℝ):ℝ:=B.lapse x*exp (-B.warp x)
def centerNullNorm(B:Branch)(x dx dt:ℝ):ℝ:=(B.lapse x)^2*dx^2-exp (2*B.warp x)*dt^2
theorem central_null(B:Branch){x:ℝ}(hx:x∈B.domain):
    0<opticalSpeed B x ∧ centerNullNorm B x 1 (opticalSpeed B x)=0:=by
  refine ⟨mul_pos (B.lapse_pos hx) (exp_pos _),?_⟩
  unfold centerNullNorm opticalSpeed
  rw [mul_pow,←exp_nat_mul]
  have E:exp (2*B.warp x)*exp (2*(-B.warp x))=1:=by rw [←exp_add,show 2*B.warp x+2*(-B.warp x)=0 by ring,exp_zero]
  have e:exp ((2:ℕ)*(-B.warp x))=exp (2*(-B.warp x)):=by norm_num
  rw [e]
  linear_combination -(B.lapse x)^2*E

def opticalKernel(t v:ℝ):ℝ:=1/(sqrt (1-v^2)*sqrt (normQ t v))
def baselineOptical(v:ℝ):ℝ:=1/sqrt (1-v^2)
def opticalWidth(t:ℝ):ℝ:=2*(∫v in (0:ℝ)..1,opticalKernel t v)
def actualWidth(B:Branch):ℝ:=2*(∫x in (0:ℝ)..B.radius,opticalSpeed B x)
theorem optical_weight(B:Branch){x:ℝ}(hx:x∈B.domain):
    opticalSpeed B x=1/(sqrt (B.y x)*sqrt (B.Q x)):=by
  have y:0<B.y x:=(B.interior_y hx).1
  have q:0<B.Q x:=(B.positive_Q (B.inner_to_closed hx)).1
  have e:exp (-B.warp x)=sqrt (B.y x):=by
    apply (pow_left_inj₀ (exp_pos _).le (sqrt_nonneg _) (by decide:2≠0)).mp
    rw [←exp_nat_mul,sq_sqrt y.le]
    convert B.exp_warp hx using 1 <;>norm_num <;>ring
  unfold opticalSpeed Branch.lapse
  rw [e]
  field_simp [y.ne',(sqrt_pos.2 y).ne',(sqrt_pos.2 q).ne']
  rw [sq_sqrt y.le]

theorem optical_chart {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:v∈Ioo (0:ℝ) 1):
    (sqrt t)*opticalSpeed (positiveBranch t ht hu) (sqrt t*v)=opticalKernel t v:=by
  have ts:0<t:=by linarith
  let B:=positiveBranch t ht hu
  have r:B.radius=sqrt t:=rfl
  have hx:sqrt t*v∈B.domain:=by
    rw [Branch.domain,r]
    constructor
    · nlinarith only [mul_pos (sqrt_pos.2 ts) hv.1,sqrt_pos.2 ts]
    · simpa using mul_lt_mul_of_pos_left hv.2 (sqrt_pos.2 ts)
  rw [optical_weight B hx,actual_Q_chart ht hu]
  have E:B.y (sqrt t*v)=t*(1-v^2):=by
    unfold B positiveBranch Branch.y
    rw [mul_pow,sq_sqrt ts.le];ring
  have P:0<1-v^2:=by nlinarith [mul_lt_mul_of_pos_left hv.2 hv.1,hv.2]
  rw [E,sqrt_mul ts.le]
  unfold opticalKernel
  field_simp [(sqrt_pos.2 ts).ne',(sqrt_pos.2 P).ne',(sqrt_pos.2 (normQ_positive ht hu ⟨hv.1.le,hv.2.le⟩)).ne']
  <;>ring

theorem actual_optical_width {t:ℝ}(ht:1≤t)(hu:t<4/3):
    actualWidth (positiveBranch t ht hu)=opticalWidth t:=by
  let B:=positiveBranch t ht hu
  have r:B.radius=sqrt t:=rfl
  have J:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (opticalSpeed B) B.radius
  rw [mul_zero,mul_one,smul_eq_mul] at J
  have E:(∫v in (0:ℝ)..1,B.radius*opticalSpeed B (B.radius*v))=
      ∫v in (0:ℝ)..1,opticalKernel t v:=by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    exact optical_chart ht hu hv
  rw [intervalIntegral.integral_const_mul,J] at E
  unfold actualWidth opticalWidth
  rw [E]
theorem baseline_integrable:IntervalIntegrable baselineOptical volume 0 1:=by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  change Integrable baselineOptical MassThermal.mu
  apply (MassThermal.betaWeight_integrable (a:=1) (b:=1/2) (by norm_num) (by norm_num)).mono'
    ((by unfold baselineOptical;fun_prop:Measurable baselineOptical).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with v hv
  have P:0<1-v:=sub_pos.mpr hv.2
  have Q:0<1-v^2:=by nlinarith [mul_lt_mul_of_pos_left hv.2 hv.1,hv.2]
  rw [Real.norm_eq_abs,abs_of_pos (by unfold baselineOptical;exact one_div_pos.mpr (sqrt_pos.2 Q))]
  unfold baselineOptical MassThermal.betaWeight
  norm_num [rpow_neg P.le,←sqrt_eq_rpow]
  apply inv_le_inv₀ (sqrt_pos.2 Q) (sqrt_pos.2 P) |>.mpr
  apply sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hv.2.le hv.1.le]

theorem baseline_exact:(∫v in (0:ℝ)..1,baselineOptical v)=π/2:=by
  have J:∀x∈Ioo (0:ℝ) 1,HasDerivAt arcsin (baselineOptical x) x:=by
    intro x hx
    simpa [baselineOptical,one_div] using (hasDerivAt_arcsin
      (by linarith [hx.1]:x≠ -1) (ne_of_lt hx.2))
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    continuous_arcsin.continuousOn J baseline_integrable
  simpa [arcsin_one,arcsin_zero] using E
#print axioms central_null
#print axioms actual_optical_width
#print axioms baseline_exact
end AdS5CFT4.Gauge.JanusTau
