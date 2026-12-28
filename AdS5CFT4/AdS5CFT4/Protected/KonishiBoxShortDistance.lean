import AdS5CFT4.Localization.BoxParameter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Actual Euclidean one-loop box in the double short-distance
trajectory (U,V)=(u,1). Its finite constant is measured from the
original real parameter integral, not inferred from anomalous
dimensions. In the chosen chart the first/second arguments are the
unit distance and the small radial square. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiBox
open Real MeasureTheory Set Filter
open AdS5CFT4.Localization.BoxRadial AdS5CFT4.Localization.BoxParameter AdS5CFT4.Localization.BoxAngular
open scoped Topology

def numerator(u t:ℝ):ℝ:= -log u-2*log t
def den(u t:ℝ):ℝ:=1-u*t*(1-t)
def kernel(u t:ℝ):ℝ:=numerator u t/den u t

def sectionBox(u:ℝ):ℝ:=smallBox (sqrt u) (arccos (sqrt u/2))

lemma physical_cross_ratios {u:ℝ}(hu:0<u)(h1:u<1):
 (sqrt u)^2=u∧D (sqrt u) (arccos (sqrt u/2))=1:=by
 have P:sqrt u<1:=by simpa using (Real.sqrt_lt_sqrt hu.le h1)
 -- explicit angle cosine
 refine ⟨sq_sqrt hu.le,?_⟩
 unfold D
 rw [cos_arccos (by linarith [sqrt_nonneg u]) (by linarith)]
 ring

lemma original_box {u:ℝ}(hu:0<u)(h1:u<1):sectionBox u=∫t,kernel u t ∂μ:=by
 unfold sectionBox smallBox
 apply integral_congr_ae
 filter_upwards with t
 unfold param D kernel numerator den
 have P:sqrt u<1:=by simpa using (Real.sqrt_lt_sqrt hu.le h1)
 rw [cos_arccos (by linarith [sqrt_nonneg u]) (by linarith)]
 have H:2*log (sqrt u)=log u:=by
   have E:=Real.log_pow (sqrt u) 2
   rw [sq_sqrt hu.le] at E
   norm_num at E
   exact E.symm
 have E:(sqrt u)^2=u:=sq_sqrt hu.le
 congr 1
 · linarith [H]
 · calc _=1-(sqrt u)^2*t*(1-t):=by ring
        _=_:=by rw [E]

lemma num_integrable(u:ℝ):Integrable (numerator u) μ:=by
 have H:=((int_pow 0).const_mul (-log u)).add ((int_log 0).const_mul 2)
 convert H using 1
 funext t
 simp [numerator,powF,logF];ring

lemma literal_baseline(u:ℝ):∫t,numerator u t ∂μ=2-log u:=by
 have E:(fun t:ℝ=>numerator u t)=(fun t:ℝ=> -log u*powF 0 t+2*logF 0 t):=by
   funext t;unfold numerator powF logF;simp;ring
 rw [E,integral_add ((int_pow 0).const_mul _) ((int_log 0).const_mul _),
      integral_const_mul,integral_const_mul,pow_value,log_value]
 norm_num;ring

lemma den_bound {u t:ℝ}(hu:0<u)(h1:u<1)(ht:t∈Ioo (0:ℝ) 1):
 0<den u t∧1-u≤den u t∧den u t≤1:=by
 have H:0≤t*(1-t):=mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
 have E:t*(1-t)≤1:=by nlinarith [sq_nonneg t,ht.2]
 unfold den
 exact ⟨by nlinarith [mul_le_mul_of_nonneg_left E hu.le],by nlinarith [mul_le_mul_of_nonneg_left E hu.le],
       by nlinarith [mul_nonneg hu.le H]⟩
lemma num_nonneg {u t:ℝ}(hu:0<u)(h1:u<1)(ht:t∈Ioo (0:ℝ) 1):0≤numerator u t:=by
 unfold numerator;linarith [log_neg hu h1,log_neg ht.1 ht.2]

lemma kernel_int {u:ℝ}(hu:0<u)(h1:u<1):Integrable (kernel u) μ:=by
 apply ((num_integrable u).div_const (1-u)).mono' (by apply Measurable.aestronglyMeasurable;unfold kernel numerator den;fun_prop)
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
 have ⟨D,L,_⟩:=den_bound hu h1 ht
 have N:=num_nonneg hu h1 ht
 unfold kernel
 rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg N D.le)]
 exact div_le_div_of_nonneg_left N (sub_pos.mpr h1) L

/-- The actual finite remainder beyond the singular log plus the
measured constant 2. This is an honest integral inequality. -/
theorem exact_constant_bound {u:ℝ}(hu:0<u)(h1:u<1):
 0≤sectionBox u-(2-log u)∧sectionBox u-(2-log u)≤u/(1-u)*(2-log u):=by
 rw [original_box hu h1,←literal_baseline u,←integral_sub (kernel_int hu h1) (num_integrable u),←integral_const_mul]
 constructor
 · apply integral_nonneg_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
   have ⟨D,_,A⟩:=den_bound hu h1 ht
   have N:=num_nonneg hu h1 ht
   unfold kernel
   have B:numerator u t≤numerator u t/den u t:=(le_div_iff₀ D).2 (by nlinarith [mul_le_mul_of_nonneg_left A N])
   exact sub_nonneg.mpr B
 · apply integral_mono_ae ((kernel_int hu h1).sub (num_integrable u)) ((num_integrable u).const_mul _)
   filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
   have ⟨D,L,_⟩:=den_bound hu h1 ht
   have N:=num_nonneg hu h1 ht
   have E:numerator u t/den u t≤numerator u t/(1-u):=div_le_div_of_nonneg_left N (sub_pos.mpr h1) L
   unfold kernel
   have X:numerator u t/(1-u)-numerator u t=u/(1-u)*numerator u t:=by field_simp [(sub_pos.mpr h1).ne'];ring
   exact (sub_le_sub_right E _).trans_eq X

lemma error_major_limit:
 Tendsto (fun u:ℝ=>u/(1-u)*(2-log u)) (𝓝[>] 0) (𝓝 0):=by
 have A:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have H:=tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
 simp only [rpow_one] at H
 have X:=((A.const_mul 2).sub H).div (A.const_sub 1) (by norm_num:1-(0:ℝ)≠0)
 simp only [mul_zero,sub_zero,zero_div] at X
 apply X.congr'
 filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u h
 have Q:1-u≠0:=(sub_pos.mpr h).ne'
 change (2*u-log u*u)/(1-u)=u/(1-u)*(2-log u)
 field_simp [Q]

/-- True measured constant in the original simultaneous short-distance
limit, not just a leading relative log asymptotic. -/
theorem short_distance_constant:
 Tendsto (fun u:ℝ=>sectionBox u+log u) (𝓝[>] 0) (𝓝 2):=by
 have E:Tendsto (fun u:ℝ=>sectionBox u-(2-log u)) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero' _ _ error_major_limit
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu h1
      exact (exact_constant_bound hu h1).1
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu h1
      exact (exact_constant_bound hu h1).2
 have H:=E.const_add 2
 simpa only [zero_add,add_zero] using H.congr (fun u=>by ring)

#print axioms exact_constant_bound
#print axioms short_distance_constant
end AdS5CFT4.Protected.KonishiBox
