import AdS5CFT4.SUSY.CollinearCauchySeed
import AdS5CFT4.SUSY.ComplexSpinEndpointMeasure
import Mathlib.MeasureTheory.Integral.Prod
/-! Real two-variable Cauchy representation of the endpoint data.
The h=1 mass is exactly the integrated Cauchy singularity. It supplies
absolute product integrability and hence genuine Fubini for every
polynomial kernel, despite the corner r→0,t→1. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Polynomial Set Filter MeasureTheory RChannel MarginalSpin PositiveLightcone CrossedDO ComplexSpin
open scoped Topology Classical

def jointKernel(w:ℝ→ℝ)(r t:ℝ):ℝ:=w r*cauchyKernel (1-r) t
def stieltjes(c:ℝ)(w:ℝ→ℝ)(t:ℝ):ℝ:=∫r,jointKernel w r t ∂endpointMeasure c

lemma actual_cauchyKernel_pos(z t:ℝ)(Z:z∈UnitOpen)(T:t∈Icc (0:ℝ) 1):
    0<cauchyKernel z t:=by
  unfold cauchyKernel
  have E:z*t≤z:=mul_le_of_le_one_right Z.1.le T.2
  exact div_pos Z.1 (by linarith [Z.2])

lemma actual_cauchyKernel_integrable(z:ℝ)(Z:z∈UnitOpen):
    Integrable (cauchyKernel z) unitMeasure:=by
  have H:ContinuousOn (cauchyKernel z) (Icc (0:ℝ) 1):=by
    unfold cauchyKernel
    have D:ContinuousOn (fun t:ℝ=>1-z*t) (Icc (0:ℝ) 1):=by fun_prop
    exact continuousOn_const.div D (fun t ht=>by
      change (1-z*t:ℝ)≠0
      have E:z*t≤z:=mul_le_of_le_one_right Z.1.le ht.2
      linarith [Z.2])
  exact H.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma actual_cauchyKernel_log(z:ℝ)(Z:z∈UnitOpen):
    ∫t,cauchyKernel z t ∂unitMeasure= -Real.log (1-z):=by
  have E:=actual_collinear_cauchy_seed 0 z Z
  have G:realLeg 0=1:=by simp [realLeg,shiftedLegendre]
  simp [cauchyWave,G,cauchyMass,actual_lc_unit_seed z Z] at E
  exact E

lemma actual_reference_plain_log{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w):
    Integrable (fun r=>w r*(-Real.log r)) (endpointMeasure c):=by
  have M:Measurable (fun r=>w r*(-Real.log r)):=Q.measurable.mul Real.measurable_log.neg
  apply Q.logmass.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
  have R:0<1-r:=by linarith [hr.2,Q.range.2]
  have T:0≤w r*(-Real.log r):=mul_nonneg P (neg_nonneg.mpr (Real.log_nonpos hr.1.le (hr.2.trans Q.range.2).le))
  rw [Real.norm_of_nonneg T,le_div_iff₀ R]
  exact mul_le_of_le_one_right T (by linarith [hr.1])

theorem actual_joint_cauchy_integrable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w):
    Integrable (Function.uncurry (jointKernel w)) ((endpointMeasure c).prod unitMeasure):=by
  have M:Measurable (Function.uncurry (jointKernel w)):=by
    unfold Function.uncurry jointKernel cauchyKernel
    have E:=Q.measurable
    fun_prop
  apply (integrable_prod_iff M.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
    change Integrable (fun t=>w r*cauchyKernel (1-r) t) unitMeasure
    exact (actual_cauchyKernel_integrable _ Z).const_mul _
  · apply (actual_reference_plain_log Q).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
    have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
    have E:∀ᵐ t ∂unitMeasure,‖jointKernel w r t‖=jointKernel w r t:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.norm_of_nonneg (mul_nonneg P (actual_cauchyKernel_pos _ _ Z (Ioo_subset_Icc_self ht)).le)
    change w r*(-Real.log r)=∫t,‖jointKernel w r t‖ ∂unitMeasure
    rw [integral_congr_ae E]
    unfold jointKernel
    rw [integral_const_mul,actual_cauchyKernel_log _ Z,show 1-(1-r)=r by ring]

theorem actual_stieltjes_integrable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w):
    Integrable (stieltjes c w) unitMeasure:=(actual_joint_cauchy_integrable Q).integral_prod_right

theorem actual_polynomial_joint_integrable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(p:ℝ[X]):
    Integrable (Function.uncurry (fun r t=>jointKernel w r t*p.eval t)) ((endpointMeasure c).prod unitMeasure):=by
  obtain ⟨C,HC⟩:=isCompact_Icc.exists_bound_of_continuousOn (p.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  have M:Measurable (Function.uncurry (fun r t=>jointKernel w r t*p.eval t)):=by
    unfold Function.uncurry jointKernel cauchyKernel
    have E:=Q.measurable
    have P:=p.continuous.measurable
    fun_prop
  have E:∀ᵐ X ∂(endpointMeasure c).prod unitMeasure,‖p.eval X.2‖≤C:=
    (Measure.ae_prod_iff_ae_ae (by exact measurableSet_le (p.continuous.measurable.comp measurable_snd).norm measurable_const)).mpr (by
      filter_upwards with r
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact HC _ (Ioo_subset_Icc_self ht))
  apply ((actual_joint_cauchy_integrable Q).norm.mul_const C).mono' M.aestronglyMeasurable
  filter_upwards [E] with X HX
  simp only [Function.uncurry,norm_mul]
  exact mul_le_mul_of_nonneg_left HX (norm_nonneg _)

theorem actual_stieltjes_legendre_read{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ):
    (∫t,stieltjes c w t*(realLeg n).eval t ∂unitMeasure)=
      (-1:ℝ)^n*cauchyMass n*(∫r,w r*lcRealSeed ((n:ℝ)+1) (1-r) ∂endpointMeasure c):=by
  have J:=actual_polynomial_joint_integrable Q (realLeg n)
  unfold stieltjes
  simp_rw [←integral_mul_const]
  rw [←integral_integral_swap J]
  have E:∀ᵐ r ∂endpointMeasure c,(∫t,jointKernel w r t*(realLeg n).eval t ∂unitMeasure)=
      w r*((-1:ℝ)^n*cauchyMass n*lcRealSeed ((n:ℝ)+1) (1-r)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
    unfold jointKernel
    simp_rw [mul_assoc,mul_comm (cauchyKernel _ _) ((realLeg n).eval _)]
    rw [integral_const_mul,←cauchyWave,actual_collinear_cauchy_seed _ _ Z]
    ring
  rw [integral_congr_ae E]
  have F:(fun r=>w r*((-1:ℝ)^n*cauchyMass n*lcRealSeed ((n:ℝ)+1) (1-r)))=
      fun r=>((-1:ℝ)^n*cauchyMass n)*(w r*lcRealSeed ((n:ℝ)+1) (1-r)):=by funext r;ring
  rw [F,integral_const_mul]

#print axioms actual_joint_cauchy_integrable
#print axioms actual_stieltjes_legendre_read
end AdS5CFT4.SUSY.CollinearCauchy
