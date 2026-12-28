import AdS5CFT4.Gauge.EguchiMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Genuine local Eguchi-Hanson soliton cap. Replace r=a by the regular
even coordinate r=a+[g(a)/a]ρ². Actual radial metric and shrinking Hopf
circle coefficients become regular at ρ=0; the physical proper-length
integral and circumference ratio give the lens quotient period, not
a condition imposed on the background parameters. Hopf topological
gluing with ψ period 4π/p is the standard lens-space input. -/
noncomputable section
namespace AdS5CFT4.Gauge.Eguchi
open Real Filter Set MeasureTheory
open scoped Topology Interval
def factor(a r:ℝ):ℝ:=(r+a)*(r^2+a^2)/r^4
def Ccap(L a:ℝ):ℝ:=g L a/a
def capRadius(L a ρ:ℝ):ℝ:=a+Ccap L a*ρ^2
def radialCoef(L a ρ:ℝ):ℝ:=4*Ccap L a/(factor a (capRadius L a ρ)*g L (capRadius L a ρ))
def fiberCoef(L a ρ:ℝ):ℝ:=Ccap L a*(capRadius L a ρ)^2*factor a (capRadius L a ρ)/4
def circumference(L a period ρ:ℝ):ℝ:=period*ρ*sqrt (fiberCoef L a ρ)
def properLength(L a ρ:ℝ):ℝ:=∫s in (0:ℝ)..ρ,sqrt (radialCoef L a s)
theorem capC_pos {a:ℝ}(ap:0<a)(L:ℝ):0<Ccap L a:=by unfold Ccap;positivity [gpos L a]
theorem cap_radius_pos {a:ℝ}(ap:0<a)(L ρ:ℝ):0<capRadius L a ρ:=by unfold capRadius;positivity [capC_pos ap L]
theorem factor_pos {a r:ℝ}(ap:0<a)(rp:0<r):0<factor a r:=by unfold factor;positivity
theorem factor_f {r:ℝ}(rp:0<r)(a:ℝ):f a r=(r-a)*factor a r:=by
  unfold f factor
  field_simp [rp.ne'] <;>ring
theorem capRadius_jet(L a ρ:ℝ):HasDerivAt (capRadius L a) (2*Ccap L a*ρ) ρ:=by
  unfold capRadius
  apply (((hasDerivAt_pow 2 ρ).const_mul (Ccap L a)).const_add a).congr_deriv
  ring
theorem actual_cap_pullback {a ρ:ℝ}(ap:0<a)(rp:0<ρ)(L:ℝ):
    deriv (capRadius L a) ρ^2/(f a (capRadius L a ρ)*g L (capRadius L a ρ))=radialCoef L a ρ ∧
    (capRadius L a ρ)^2*f a (capRadius L a ρ)/4=ρ^2*fiberCoef L a ρ:=by
  have C:=capC_pos ap L
  have R:=cap_radius_pos ap L ρ
  have B:=factor_pos ap R
  have G:=gpos L (capRadius L a ρ)
  rw [(capRadius_jet L a ρ).deriv,factor_f R]
  have E:capRadius L a ρ-a=Ccap L a*ρ^2:=by unfold capRadius;ring
  rw [E]
  constructor
  · unfold radialCoef
    field_simp [C.ne',rp.ne',B.ne',G.ne'] <;>ring
  · unfold fiberCoef;ring
theorem cap_values {a:ℝ}(ap:0<a)(L:ℝ):
    radialCoef L a 0=1∧fiberCoef L a 0=g L a:=by
  have G:=gpos L a
  unfold radialCoef fiberCoef capRadius Ccap factor
  norm_num
  constructor <;>field_simp [ap.ne',G.ne'] <;>ring
theorem regular_positive {a:ℝ}(ap:0<a)(L ρ:ℝ):0<radialCoef L a ρ ∧ 0<fiberCoef L a ρ:=by
  unfold radialCoef fiberCoef
  refine ⟨?_,?_⟩ <;>positivity [capC_pos ap L,cap_radius_pos ap L ρ,factor_pos ap (cap_radius_pos ap L ρ),gpos L (capRadius L a ρ)]
theorem measured_even(L a ρ:ℝ):
    radialCoef L a (-ρ)=radialCoef L a ρ∧fiberCoef L a (-ρ)=fiberCoef L a ρ:=by
  have E:capRadius L a (-ρ)=capRadius L a ρ:=by unfold capRadius;ring
  simp [radialCoef,fiberCoef,E]
theorem actual_length_jet {a:ℝ}(ap:0<a)(L:ℝ):
    HasDerivAt (properLength L a) 1 0:=by
  have C:∀ρ:ℝ,ContinuousAt (fun u=>sqrt (radialCoef L a u)) ρ:=by
    intro ρ
    have R:=cap_radius_pos ap L ρ
    have F:=factor_pos ap R
    have G:=gpos L (capRadius L a ρ)
    have B:=capC_pos ap L
    unfold radialCoef factor capRadius g
    fun_prop (disch := positivity)
  have M:Continuous (fun u=>sqrt (radialCoef L a u)):=continuous_iff_continuousAt.mpr C
  have E:=intervalIntegral.integral_hasDerivAt_right (M.intervalIntegrable 0 0) (M.stronglyMeasurableAtFilter ..) (C 0)
  change HasDerivAt (fun u:ℝ=>∫ (x:ℝ) in (0:ℝ)..u, sqrt (radialCoef L a x)) 1 0
  convert E using 1
  simp [(cap_values ap L).1]
theorem actual_circle_ratio {a:ℝ}(ap:0<a)(L period:ℝ):
    Tendsto (fun ρ=>circumference L a period ρ/properLength L a ρ) (𝓝[>] (0:ℝ)) (𝓝 (period*sqrt (g L a))) :=by
  have E:=actual_length_jet ap L
  have P:properLength L a 0=0:=by simp [properLength]
  have T:(Tendsto (slope (properLength L a) 0) (𝓝[>] (0:ℝ)) (𝓝 1)):=
    E.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have J:∀ρ:ℝ,slope (properLength L a) 0 ρ=properLength L a ρ/ρ:=by
    intro ρ; simp [slope_fun_def_field,P]
  have T' : Tendsto (fun ρ=>properLength L a ρ/ρ) (𝓝[>] (0:ℝ)) (𝓝 1):=T.congr (fun ρ=>J ρ)
  have C:ContinuousAt (fiberCoef L a) 0:=by
    have B:=capC_pos ap L
    unfold fiberCoef factor capRadius
    fun_prop (disch := positivity)
  have K:ContinuousAt (fun u=>period*sqrt (fiberCoef L a u)) 0:=C.sqrt.const_mul period
  have K0:period*sqrt (fiberCoef L a 0)=period*sqrt (g L a):=by rw [(cap_values ap L).2]
  have H:Filter.Tendsto (fun ρ=>(period*sqrt (fiberCoef L a ρ))/(properLength L a ρ/ρ)) (𝓝[>] (0:ℝ))
      (𝓝 (period*sqrt (g L a))):=by
    have X:=(K.tendsto.mono_left nhdsWithin_le_nhds).div T' (by norm_num: (1:ℝ)≠0)
    rw [K0,div_one] at X
    exact X
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have R:ρ≠0:=(show 0<ρ from hρ).ne'
  unfold circumference
  rw [div_div_eq_mul_div]
  ring
def lensPeriod(p:ℕ):ℝ:=4*π/p
theorem no_cone_iff {L a:ℝ}(lp:0<L)(ap:0<a){p:ℕ}(pp:0<p):
    lensPeriod p*sqrt (g L a)=2*π ↔ a^2=L^2*((p:ℝ)^2/4-1):=by
  have P:0<(p:ℝ):=by exact_mod_cast pp
  have G:=gpos L a
  have E:lensPeriod p*sqrt (g L a)=2*π↔sqrt (g L a)=(p:ℝ)/2:=by
    unfold lensPeriod
    constructor <;>intro H <;>field_simp [P.ne',pi_ne_zero] at H ⊢ <;>linarith only [H]
  rw [E,sqrt_eq_iff_eq_sq G.le (by positivity)]
  unfold g
  constructor <;>intro H <;>field_simp [lp.ne'] at H ⊢ <;>linear_combination H
def physicalCap(L:ℝ)(p:ℕ):ℝ:=L*sqrt ((p:ℝ)^2/4-1)
theorem physical_cap_branch {L:ℝ}(lp:0<L){p:ℕ}(pp:3≤p):
    0<physicalCap L p ∧ lensPeriod p*sqrt (g L (physicalCap L p))=2*π:=by
  have P:(3:ℝ)≤p:=by exact_mod_cast pp
  have H:0<(p:ℝ)^2/4-1:=by nlinarith
  have A:0<physicalCap L p:=by unfold physicalCap;positivity
  refine ⟨A,(no_cone_iff lp A (by omega)).mpr ?_⟩
  unfold physicalCap
  rw [mul_pow,sq_sqrt H.le]
#print axioms actual_cap_pullback
#print axioms actual_circle_ratio
#print axioms physical_cap_branch
end AdS5CFT4.Gauge.Eguchi
