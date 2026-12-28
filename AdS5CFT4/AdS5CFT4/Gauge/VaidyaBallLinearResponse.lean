import AdS5CFT4.Gauge.VaidyaBallHemisphere
import AdS5CFT4.Gauge.ThermalBallTrialIntegral
/-! True first response in an arbitrary bounded measurable homogeneous
Vaidya profile. Parameter m is dimensionless final mass; the original
bulk mass is M(v)=m L⁸/R⁴ p(v). Rationalization yields an integrable
majorant independent of m and the sharpness of the shell. This is
exactly the area response on the vacuum extremal embedding. The
usual identification with the first HRT entropy response requires
a fixed-boundary stationary differentiable HRT branch. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Ball
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Gauge.ThermalBall
def massFamily (L R m:ℝ) (p:ℝ→ℝ):ℝ→ℝ:=fun v=>m*L^8/R^4*p v
def coef (tb R:ℝ) (p:ℝ→ℝ) (t:ℝ):ℝ:=linCoeff t*p (vCoord tb R t)
theorem q_family {L R:ℝ} (lp:0<L) (rp:0<R) {tb t m:ℝ} (ht:t∈Ioo (0:ℝ) 1) (p:ℝ→ℝ):
    q L tb R t (massFamily L R m p)=1+m*coef tb R p t:=by
  unfold q dimensionless massFamily coef linCoeff
  rw [ang_sq ht]
  field_simp [lp.ne',rp.ne'] <;>ring
def excess (tb R m:ℝ) (p:ℝ→ℝ) (t:ℝ):ℝ:=
  angularWeight t*(sqrt (1+m*coef tb R p t)-1)
def linearDensity (tb R m:ℝ) (p:ℝ→ℝ) (t:ℝ):ℝ:=
  angularWeight t*coef tb R p t/(sqrt (1+m*coef tb R p t)+1)
def shapeResponse (tb R:ℝ) (p:ℝ→ℝ):ℝ:=
  ∫t:ℝ in Ioo 0 1,ThermalBall.firstDensity t*p (vCoord tb R t)
def areaExcess (tb R m:ℝ) (p:ℝ→ℝ):ℝ:=∫t:ℝ in Ioo 0 1,excess tb R m p t
theorem coef_nonneg {tb R t:ℝ} (ht:t∈Ioo (0:ℝ) 1) {p:ℝ→ℝ} (P:∀v,0≤p v):
    0≤coef tb R p t:=by
  unfold coef linCoeff
  exact mul_nonneg (mul_nonneg (sqrt_pos.mp (ang_pos ht)).le (by positivity)) (P _)
theorem rationalized {tb R t m:ℝ} (ht:t∈Ioo (0:ℝ) 1) (hm:0<m) {p:ℝ→ℝ} (P:∀v,0≤p v):
    excess tb R m p t=m*linearDensity tb R m p t:=by
  have H:0≤1+m*coef tb R p t:=by positivity [coef_nonneg (tb:=tb) (R:=R) ht P]
  let s:=sqrt (1+m*coef tb R p t)
  have S:s^2=1+m*coef tb R p t:=sq_sqrt H
  have D:s+1≠0:=by unfold s;positivity
  unfold excess linearDensity
  change angularWeight t*(s-1)=m*(angularWeight t*coef tb R p t/(s+1))
  field_simp [D]
  linear_combination angularWeight t*S
theorem density_point (tb R t:ℝ) (p:ℝ→ℝ):
    Tendsto (fun m:ℝ=>linearDensity tb R m p t) (𝓝[>] (0:ℝ)) (𝓝 (ThermalBall.firstDensity t*p (vCoord tb R t))):=by
  have H:ContinuousAt (fun m:ℝ=>linearDensity tb R m p t) 0:=by
    unfold linearDensity
    have A:ContinuousAt (fun m:ℝ=>1+m*coef tb R p t) 0:=
      continuousAt_const.add (continuous_id.continuousAt.mul continuousAt_const)
    exact continuousAt_const.div (A.sqrt.add continuousAt_const) (by change sqrt (1+0*coef tb R p t)+1≠0;positivity)
  have E:linearDensity tb R 0 p t=ThermalBall.firstDensity t*p (vCoord tb R t):=by unfold linearDensity ThermalBall.firstDensity coef;norm_num;ring
  simpa only [E] using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem density_domination {tb R t m:ℝ} (ht:t∈Ioo (0:ℝ) 1) (hm:0≤m) {p:ℝ→ℝ} (P:∀v,0≤p v ∧ p v≤1):
    ‖linearDensity tb R m p t‖≤t:=by
  have H:0≤coef tb R p t:=coef_nonneg ht (fun v=>(P v).1)
  have A:0≤angularWeight t:=div_nonneg (sqrt_nonneg _) (pow_nonneg ht.1.le _)
  have G:1≤sqrt (1+m*coef tb R p t)+1:=by linarith [sqrt_nonneg (1+m*coef tb R p t)]
  have X:0≤angularWeight t*coef tb R p t:=mul_nonneg A H
  unfold linearDensity
  rw [Real.norm_of_nonneg (div_nonneg X (by linarith))]
  have E:angularWeight t*coef tb R p t=moment 0 t*p (vCoord tb R t):=by
    have F:=firstDensity_poly ht
    unfold ThermalBall.firstDensity at F
    unfold coef
    linear_combination p (vCoord tb R t)*2*F
  have a:ang t≤1:=by unfold ang;exact (sqrt_le_left zero_le_one).mpr (by linarith [sq_nonneg t])
  calc _≤angularWeight t*coef tb R p t:=div_le_self X G
       _=moment 0 t*p (vCoord tb R t):=E
       _≤moment 0 t*1:=mul_le_mul_of_nonneg_left (P _).2 (by unfold moment ang;positivity [ht.1])
       _≤t:=by
         unfold moment
         simp only [zero_mul,zero_add,pow_one,mul_one]
         have H:(ang t)^3≤1:=by simpa using pow_le_pow_left₀ (show 0≤ang t from sqrt_nonneg _) a 3
         simpa using mul_le_mul_of_nonneg_left H ht.1.le
theorem density_measurable (tb R m:ℝ) {p:ℝ→ℝ} (P:Measurable p):
    Measurable (linearDensity tb R m p):=by
  have A:Measurable (fun t:ℝ=>p (vCoord tb R t)):=P.comp (by unfold vCoord;fun_prop)
  have C:Measurable (coef tb R p):=by
    unfold coef
    exact (show Measurable linCoeff by unfold linCoeff;fun_prop).mul A
  have W:Measurable angularWeight:=by unfold angularWeight ang;fun_prop
  unfold linearDensity
  exact (W.mul C).div (((measurable_const.add (C.const_mul m)).sqrt).add measurable_const)
theorem linear_integrable {tb R m:ℝ} (hm:0≤m) {p:ℝ→ℝ} (Pm:Measurable p) (P:∀v,0≤p v ∧ p v≤1):
    IntegrableOn (linearDensity tb R m p) (Ioo (0:ℝ) 1):=by
  have I:IntegrableOn (fun t:ℝ=>t) (Ioo (0:ℝ) 1):=continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply I.mono' (density_measurable tb R m Pm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  exact density_domination ht hm P
theorem actual_linear_response (tb R:ℝ) {p:ℝ→ℝ} (Pm:Measurable p) (P:∀v,0≤p v ∧ p v≤1):
    Tendsto (fun m:ℝ=>areaExcess tb R m p/m) (𝓝[>] (0:ℝ)) (𝓝 (shapeResponse tb R p)):=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have I:Integrable (fun t:ℝ=>t) μ:=continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have near:∀ᶠ m:ℝ in 𝓝[>] (0:ℝ),0<m:=self_mem_nhdsWithin
  have D:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=fun m=>linearDensity tb R m p)
    (f:=fun t=>ThermalBall.firstDensity t*p (vCoord tb R t)) (fun t=>t)
    (Eventually.of_forall fun m=>(density_measurable tb R m Pm).aestronglyMeasurable)
    (near.mono fun m hm=>by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
      exact density_domination ht (show 0<m from hm).le P) I (Eventually.of_forall fun t=>density_point tb R t p)
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have h0:0<m:=hm
  unfold areaExcess
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht=>rationalized ht h0 (fun v=>(P v).1)),integral_const_mul]
  change (∫ t:ℝ in Ioo 0 1,linearDensity tb R m p t)=m*(∫ t:ℝ in Ioo 0 1,linearDensity tb R m p t)/m
  field_simp [h0.ne']
#print axioms actual_linear_response
end AdS5CFT4.Gauge.Vaidya.Ball

