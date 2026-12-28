import AdS5CFT4.Gauge.BlackSingularGeodesic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual inward radial first-integral near the singularity:
finite affine time and its exact scale, on the nonradial J≠0
branch. The near-zero primitive is positive and finite; this is
not the boundary Killing clock. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackSingular
open Real Set Filter MeasureTheory
open scoped Interval Topology
def affineDensity(μ E J r:ℝ):ℝ:=r^2/sqrt (pol μ E J r)
def affine(μ E J r:ℝ):ℝ:=∫s in (0:ℝ)..r,affineDensity μ E J s
def affineKernel(μ E J r t:ℝ):ℝ:=t^2/sqrt (pol μ E J (r*t))
theorem actual_affine_scale {μ E J r:ℝ}(hr:0<r):
    affine μ E J r/r^3=∫t in (0:ℝ)..1,affineKernel μ E J r t:=by
  have H:=intervalIntegral.integral_comp_mul_left (affineDensity μ E J) (a:=0) (b:=1) hr.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at H
  unfold affine
  have M:(fun t=>affineDensity μ E J (r*t))=fun t=>r^2*affineKernel μ E J r t:=by
    funext t
    unfold affineDensity affineKernel
    ring
  rw [M,intervalIntegral.integral_const_mul] at H
  field_simp [hr.ne'] at H ⊢
  linarith
theorem pol_positive_uniform {μ J:ℝ}(hm:0<μ)(hJ:J≠0)(E:ℝ):
    ∀ᶠr:ℝ in 𝓝 0,∀t∈Icc (0:ℝ) 1,μ*J^2/2≤pol μ E J (r*t):=by
  have P:0<μ*J^2:=mul_pos hm (sq_pos_of_ne_zero hJ)
  have C:ContinuousAt (pol μ E J) 0:=by unfold pol;fun_prop
  have H:μ*J^2/2<pol μ E J 0:=by
    have E0:pol μ E J 0=μ*J^2:=by simp [pol]
    rw [E0]
    linarith
  have V:∀ᶠr:ℝ in 𝓝 0,μ*J^2/2<pol μ E J r:=C.tendsto (Ioi_mem_nhds H)
  obtain ⟨d,dp,hd⟩:=Metric.mem_nhds_iff.mp V
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) dp] with r hr t ht
  have T:r*t∈Metric.ball (0:ℝ) d:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1]
    have H:|r|<d:=by simpa [Metric.mem_ball,Real.dist_eq] using hr
    exact ((mul_le_of_le_one_right (abs_nonneg r) ht.2)).trans_lt H
  exact (hd T).le

theorem actual_affine_limit {μ J:ℝ}(hm:0<μ)(hJ:J≠0)(E:ℝ):
    Tendsto (fun r=>affine μ E J r/r^3) (𝓝[>] (0:ℝ)) (𝓝 (1/(3*sqrt (μ*J^2)))):=by
  have A:0<μ*J^2/2:=by positivity
  let μv:=volume.restrict (Ioc (0:ℝ) 1)
  let K:=1/sqrt (μ*J^2/2)
  have M(r:ℝ):Measurable (affineKernel μ E J r):=by unfold affineKernel pol;fun_prop
  have B:∀ᶠr:ℝ in 𝓝[>] 0,∀ᵐt ∂μv,‖affineKernel μ E J r t‖≤K:=by
    filter_upwards [(pol_positive_uniform hm hJ E).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have N:μ*J^2/2≤pol μ E J (r*t):=hr t ⟨ht.1.le,ht.2⟩
    have D:=sqrt_pos.mpr (A.trans_le N)
    rw [Real.norm_of_nonneg (show 0≤affineKernel μ E J r t by unfold affineKernel;positivity)]
    unfold affineKernel K
    calc
      _≤1/sqrt (pol μ E J (r*t)):=div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)]) (sqrt_nonneg _)
      _≤_:=one_div_le_one_div_of_le (sqrt_pos.mpr A) (sqrt_le_sqrt N)
  have I:Integrable (fun _:ℝ=>K) μv:=by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_const
  have D:∀ᵐt ∂μv,Tendsto (fun r=>affineKernel μ E J r t) (𝓝[>] 0)
      (𝓝 (t^2/sqrt (μ*J^2))):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have P:0<μ*J^2:=mul_pos hm (sq_pos_of_ne_zero hJ)
    have X:ContinuousAt (fun r:ℝ=>pol μ E J (r*t)) 0:=by unfold pol;fun_prop
    have C:ContinuousAt (fun r:ℝ=>affineKernel μ E J r t) 0:=by
      unfold affineKernel
      exact continuousAt_const.div X.sqrt (by simp [pol]; exact (sqrt_pos.mpr P).ne')
    simpa [affineKernel,pol] using C.tendsto.mono_left nhdsWithin_le_nhds
  have L:=tendsto_integral_filter_of_dominated_convergence (μ:=μv) (fun _=>K)
    (Eventually.of_forall (fun r=>(M r).aestronglyMeasurable)) B I D
  have E0:(∫t in (0:ℝ)..1,t^2/sqrt (μ*J^2))=1/(3*sqrt (μ*J^2)):=by
    rw [intervalIntegral.integral_div,integral_pow];norm_num;ring
  have Q:Tendsto (fun r=>∫t in (0:ℝ)..1,affineKernel μ E J r t) (𝓝[>] 0)
      (𝓝 (1/(3*sqrt (μ*J^2)))):=by
    rw [←E0]
    simpa only [intervalIntegral.integral_of_le zero_le_one,μv] using L
  apply Q.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  exact (actual_affine_scale (show 0<r from hr)).symm

theorem actual_affine_jet {μ E J r:ℝ}(hr:0<r)(pos:∀s∈Icc (0:ℝ) r,0<pol μ E J s):
    HasDerivAt (affine μ E J) (affineDensity μ E J r) r:=by
  have P:ContinuousOn (pol μ E J) (Icc (0:ℝ) r):=by unfold pol;fun_prop
  have C:ContinuousOn (affineDensity μ E J) (Icc (0:ℝ) r):=
    (continuousOn_id.pow 2).div P.sqrt (fun s hs=>(sqrt_pos.mpr (pos s hs)).ne')
  have Q:ContinuousAt (affineDensity μ E J) r:=by
    unfold affineDensity pol
    have H:=pos r ⟨hr.le,le_rfl⟩
    unfold pol at H
    fun_prop (disch:=positivity)
  have M:Measurable (affineDensity μ E J):=by unfold affineDensity pol;fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable_of_Icc hr.le)
    M.aestronglyMeasurable.stronglyMeasurableAtFilter Q
theorem actual_affine_time_orientation {μ E J r:ℝ}(hr:0<r)(hp:0<pol μ E J r):
    affineDensity μ E J r*inward μ E J r= -1:=by
  unfold affineDensity inward
  field_simp [hr.ne',(sqrt_pos.mpr hp).ne'] <;>ring
#print axioms actual_affine_scale
#print axioms actual_affine_limit
#print axioms actual_affine_jet
#print axioms actual_affine_time_orientation
end AdS5CFT4.Gauge.BlackSingular
