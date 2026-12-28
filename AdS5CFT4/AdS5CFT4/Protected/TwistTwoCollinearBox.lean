import AdS5CFT4.Protected.Cubic3333BoxCrossing
/-! Original scalar-box collinear limit at fixed z=1−V in [0,1).
The true Feynman denominator is retained before taking U→0;
a quantitative dominated remainder gives the finite part, not
only the logarithmic singularity. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Real MeasureTheory Set Filter
open AdS5CFT4.Localization.BoxRadial
open AdS5CFT4.Protected.KonishiBox (numerator num_integrable num_nonneg literal_baseline)
open AdS5CFT4.Protected.CubicColor (measuredBox)
open scoped Topology

def den0(z t:ℝ):ℝ:=1-z*t
def denU(u z t:ℝ):ℝ:=den0 z t-u*t*(1-t)
def colLog(z:ℝ):ℝ:=∫t,1/den0 z t ∂μ
def colConst(z:ℝ):ℝ:=∫t,(-2*log t)/den0 z t ∂μ
def baseIntegral(u z:ℝ):ℝ:=∫t,numerator u t/den0 z t ∂μ

lemma denominator_bounds{u z t:ℝ}(hz:0≤z)(hz1:z<1)(hu:0<u)
 (hu1:u<(1-z)/2)(ht:t∈Ioo (0:ℝ) 1):
 1-z≤den0 z t∧(1-z)/2≤denU u z t∧denU u z t≤den0 z t:=by
 have H:0≤t*(1-t):=mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
 have J:t*(1-t)≤1:=by nlinarith [sq_nonneg t]
 unfold denU den0
 constructor
 · nlinarith [mul_nonneg hz (sub_nonneg.mpr ht.2.le)]
 constructor
 · nlinarith [mul_nonneg hz (sub_nonneg.mpr ht.2.le),mul_le_mul_of_nonneg_left J hu.le]
 · nlinarith [mul_nonneg hu.le H]

lemma divide_integrable(f d:ℝ→ℝ)(mf:Measurable f)(md:Measurable d)(hf:Integrable f μ)
 {δ:ℝ}(hδ:0<δ)(hl:∀t∈Ioo (0:ℝ) 1,δ≤d t):
 Integrable (fun t=>f t/d t) μ:=by
 apply (hf.div_const δ).mono (mf.div md).aestronglyMeasurable
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
 have D:0<d t:=hδ.trans_le (hl t ht)
 simp only [Pi.div_apply,Real.norm_eq_abs,abs_div,abs_of_pos D,abs_of_pos hδ]
 exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hl t ht)

lemma fun_log_integrable:Integrable (fun t:ℝ=> -2*log t) μ:=by
 have H:=(int_log 0).const_mul 2
 simpa [logF] using H

lemma base_den_lower{z:ℝ}(hz:0≤z)(h1:z<1)(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):1-z≤den0 z t:=by
 unfold den0
 nlinarith [mul_nonneg hz (sub_nonneg.mpr ht.2.le)]

lemma actual_base_split(u:ℝ){z:ℝ}(hz:0≤z)(h1:z<1):
 baseIntegral u z= -log u*colLog z+colConst z:=by
 have A:=divide_integrable (fun _=>1) (den0 z) measurable_const (by unfold den0;fun_prop)
   (integrable_const (1:ℝ)) (sub_pos.mpr h1) (base_den_lower hz h1)
 have B:=divide_integrable (fun t=> -2*log t) (den0 z) (by fun_prop) (by unfold den0;fun_prop)
   fun_log_integrable (sub_pos.mpr h1) (base_den_lower hz h1)
 unfold baseIntegral colLog colConst
 have E(t:ℝ):numerator u t/den0 z t=(-log u)*(1/den0 z t)+(-2*log t)/den0 z t:=by unfold numerator;ring
 simp_rw [E]
 rw [integral_add (A.const_mul _) B,integral_const_mul]

lemma original_den_read(u z:ℝ):
 measuredBox u (1-z)=∫t,numerator u t/denU u z t ∂μ:=by
 unfold measuredBox numerator denU den0
 apply integral_congr_ae
 filter_upwards with t
 congr 1
 ring

theorem actual_collinear_remainder{u z:ℝ}(hz:0≤z)(hz1:z<1)(hu:0<u)(hu1:u<(1-z)/2):
 0 ≤ measuredBox u (1-z)-baseIntegral u z∧
 measuredBox u (1-z)-baseIntegral u z≤2*u/(1-z)^2*(2-log u):=by
 have H:0<1-z:=sub_pos.mpr hz1
 have H1:u<1:=by linarith
 have A:=divide_integrable (numerator u) (denU u z) (by unfold numerator;fun_prop)
  (by unfold denU den0;fun_prop) (num_integrable u) (show 0<(1-z)/2 by linarith)
  (fun t ht=>(denominator_bounds hz hz1 hu hu1 ht).2.1)
 have B:=divide_integrable (numerator u) (den0 z) (by unfold numerator;fun_prop)
  (by unfold den0;fun_prop) (num_integrable u) H (base_den_lower hz hz1)
 have C:Integrable (fun t:ℝ=>2*u/(1-z)^2*numerator u t) μ:=(num_integrable u).const_mul _
 rw [original_den_read,baseIntegral,←integral_sub A B,←literal_baseline u,←integral_const_mul]
 constructor
 · apply integral_nonneg_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
   obtain ⟨d0,d1,dd⟩:=denominator_bounds hz hz1 hu hu1 ht
   have d:0<denU u z t:=by linarith
   exact sub_nonneg.mpr (div_le_div_of_nonneg_left (num_nonneg hu H1 ht) d dd)
 · apply integral_mono_ae (A.sub B) C
   filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
   obtain ⟨d0,d1,dd⟩:=denominator_bounds hz hz1 hu hu1 ht
   have P:0<den0 z t:=H.trans_le d0
   have Q:0<denU u z t:=by linarith
   have T:0≤t*(1-t):=mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
   have t1:t*(1-t)≤1:=by nlinarith [sq_nonneg t]
   have F:0≤numerator u t:=num_nonneg hu H1 ht
   have Z: numerator u t/denU u z t-numerator u t/den0 z t=
      numerator u t*(u*(t*(1-t)))/(denU u z t*den0 z t):=by
    field_simp [P.ne',Q.ne']
    unfold denU den0
    ring
   simp only [Pi.sub_apply]
   rw [Z]
   calc _≤numerator u t*u/(denU u z t*den0 z t):=by
         apply div_le_div_of_nonneg_right _ (mul_nonneg Q.le P.le)
         apply mul_le_mul_of_nonneg_left _ F
         exact mul_le_of_le_one_right hu.le t1
       _≤numerator u t*u/((1-z)^2/2):=by
         apply div_le_div_of_nonneg_left (mul_nonneg F hu.le) (by positivity)
         nlinarith [mul_le_mul d1 d0 H.le Q.le]
       _=_:=by field_simp [H.ne']

theorem actual_collinear_finite{z:ℝ}(hz:0≤z)(hz1:z<1):
 Tendsto (fun u:ℝ=>measuredBox u (1-z)+log u*colLog z-colConst z) (𝓝[>] 0) (𝓝 0):=by
 have A:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have H:=tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
 simp only [rpow_one] at H
 have M:=((A.const_mul 2).sub H).const_mul (2/(1-z)^2)
 simp only [mul_zero,sub_zero] at M
 have B:Tendsto (fun u:ℝ=>2*u/(1-z)^2*(2-log u)) (𝓝[>] 0) (𝓝 0):=M.congr (fun u=>by ring)
 apply squeeze_zero' _ _ B
 · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<(1-z)/2 by linarith))] with u hu h
   have E:0<u:=hu
   rw [show measuredBox u (1-z)+log u*colLog z-colConst z=measuredBox u (1-z)-baseIntegral u z by
     rw [actual_base_split u hz hz1];ring]
   exact (actual_collinear_remainder hz hz1 E h).1
 · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<(1-z)/2 by linarith))] with u hu h
   have E:0<u:=hu
   rw [show measuredBox u (1-z)+log u*colLog z-colConst z=measuredBox u (1-z)-baseIntegral u z by
     rw [actual_base_split u hz hz1];ring]
   exact (actual_collinear_remainder hz hz1 E h).2

#print axioms actual_collinear_remainder
#print axioms actual_collinear_finite
end AdS5CFT4.Protected.HighSpin.FiniteOPE
