import AdS5CFT4.SUSY.IntegratedRadialBoxDen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
/-! Actual barred D1111 Euclidean Feynman parameter from I4.
The physical identification is the original scalar box (already
checked in BoxParameter/BoxKelvin/BoxPolylog). Here we prove
absolute L¹ and a uniform logarithmic bound on the radial region. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Set MeasureTheory Filter
open scoped Topology
lemma den_box_range{r η:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1):
 (4/9:ℝ)≤denPlus r η∧denPlus r η≤16/9∧(4/9:ℝ)≤denMinus r η∧denMinus r η≤16/9:=by
 have H:=abs_le.mp hη
 have A:=mul_nonneg hr.le (show 0≤1+η by linarith)
 have B:=mul_nonneg hr.le (show 0≤1-η by linarith)
 have C:=pow_le_pow_left₀ (by norm_num:0≤(2/3:ℝ)) (show 2/3≤1-r by linarith) 2
 have D:=pow_le_pow_left₀ (by positivity:0≤1+r) (show 1+r≤4/3 by linarith) 2
 unfold denPlus denMinus
 exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
theorem radialUV_box_bounds{r η:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1):
 r^2≤radialU r η∧radialU r η≤9∧0≤radialV r η∧radialV r η≤16:=by
 obtain ⟨A,B,C,D⟩:=den_box_range hr hR hη
 have E:0<denPlus r η:=by linarith
 have F:0≤denMinus r η:=by linarith
 have M:0<denPlus r η^2:=sq_pos_of_pos E
 unfold radialU radialV
 refine ⟨(le_div_iff₀ M).2 ?_,(div_le_iff₀ M).2 ?_,by positivity,(div_le_iff₀ M).2 ?_⟩
 · have H:=pow_le_pow_left₀ E.le B 2
   simpa [mul_comm] using mul_le_mul_of_nonneg_left (show denPlus r η^2≤16 by nlinarith) (sq_nonneg r)
 · have H:=pow_le_pow_left₀ (by norm_num:0≤(4/9:ℝ)) A 2
   have J:=pow_le_pow_left₀ hr.le hR 2
   nlinarith
 · have H:=pow_le_pow_left₀ (by norm_num:0≤(4/9:ℝ)) A 2
   have J:=pow_le_pow_left₀ F D 2
   nlinarith
theorem radial_log_bound{r η:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1):
 |log (radialU r η)|≤-2*log r+log 9:=by
 obtain ⟨A,B,-,-⟩:=radialUV_box_bounds hr hR hη
 have P:0<radialU r η:=(sq_pos_of_pos hr).trans_le A
 have L:=log_le_log (sq_pos_of_pos hr) A
 have H:=log_le_log P B
 rw [log_pow] at L
 push_cast at L
 have R:=log_nonpos hr.le (show r≤1 by linarith)
 have J:=log_nonneg (by norm_num:1≤(9:ℝ))
 exact abs_le.mpr ⟨by linarith,by linarith⟩
def boxParam(r η t:ℝ):ℝ:=(-log (radialU r η)-2*log t)/boxDen r η t
def actualD1111(r η:ℝ):ℝ:=∫t in Ioc (0:ℝ) 1,boxParam r η t
def boxLogMajor(r:ℝ):ℝ:=-2*log r+log 9+2
lemma box_log_major_nonneg{r:ℝ}(hr:0<r)(hr':r≤1):0≤boxLogMajor r:=by
 unfold boxLogMajor
 linarith [log_nonpos hr.le hr',log_nonneg (by norm_num:1≤(9:ℝ))]

lemma box_param_log_int(r:ℝ):IntegrableOn (fun t:ℝ=>16*(-2*log r+log 9-2*log t)) (Ioc 0 1):=by
 apply Integrable.const_mul
 exact (integrable_const _).sub ((intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).1.const_mul 2)
theorem actual_box_param_bound{r η t:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1)(ht:t∈Ioc (0:ℝ) 1):
 ‖boxParam r η t‖≤16*(-2*log r+log 9-2*log t):=by
 have H:=actual_box_den_lower hr hR hη ⟨ht.1.le,ht.2⟩
 have P:0<boxDen r η t:=lt_of_lt_of_le (by norm_num) H
 have R:=radial_log_bound hr hR hη
 have T:=log_nonpos ht.1.le ht.2
 have B:‖-log (radialU r η)-2*log t‖≤-2*log r+log 9-2*log t:=by
   rw [Real.norm_eq_abs]
   rcases abs_le.mp R with ⟨A,B⟩
   exact abs_le.mpr ⟨by linarith,by linarith⟩
 rw [boxParam,norm_div,Real.norm_of_nonneg P.le]
 calc
   _≤(-2*log r+log 9-2*log t)/boxDen r η t:=div_le_div_of_nonneg_right B P.le
   _≤(-2*log r+log 9-2*log t)/(1/16:ℝ):=
      div_le_div_of_nonneg_left ((norm_nonneg _).trans B) (by norm_num) H
   _=_:=by ring
theorem actual_box_abs_bound{r η:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1):
 IntegrableOn (boxParam r η) (Ioc 0 1) ∧ ‖actualD1111 r η‖≤16*boxLogMajor r:=by
 have M:=box_param_log_int r
 have H:∀ᵐt ∂volume.restrict (Ioc (0:ℝ) 1),‖boxParam r η t‖≤16*(-2*log r+log 9-2*log t):=by
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
   exact actual_box_param_bound hr hR hη ht
 have J:IntegrableOn (boxParam r η) (Ioc 0 1):=
   M.mono' (by apply Measurable.aestronglyMeasurable;unfold boxParam boxDen;fun_prop) H
 refine ⟨J,?_⟩
 calc
   _≤∫t in Ioc (0:ℝ) 1,‖boxParam r η t‖:=norm_integral_le_integral_norm _
   _≤∫t in Ioc (0:ℝ) 1,16*(-2*log r+log 9-2*log t):=integral_mono_ae J.norm M H
   _=_:=by
     rw [integral_const_mul,integral_sub (integrable_const _) ((intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).1.const_mul 2),
         integral_const_mul,integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
     rw [←intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),integral_log]
     simp [boxLogMajor]
     <;>ring
lemma actualD1111_measurable:Measurable (fun z:ℝ×ℝ=>actualD1111 z.1 z.2):=by
 unfold actualD1111
 have H:Measurable (fun q:(ℝ×ℝ)×ℝ=>boxParam q.1.1 q.1.2 q.2):=by
   unfold boxParam boxDen radialU radialV denPlus denMinus;fun_prop
 exact H.stronglyMeasurable.integral_prod_right'.measurable
#print axioms radialUV_box_bounds
#print axioms actual_box_abs_bound
#print axioms actualD1111_measurable
end AdS5CFT4.SUSY.IntegratedRadial
