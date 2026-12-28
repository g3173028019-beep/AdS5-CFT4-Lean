import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Reusable vacuum strip variational problem in hyperbolic coordinates

Mathematical extraction from the team's 4/3 project; see the individual
source hashes below. The strip integrand z⁻²√(1+p²), endpoint subtractions
and scale minimization are dimension-independent on this three-dimensional
slice. Only those common proofs are selected; no RT entropy prefactor,
mutual information, thermal warp factor or matter content is transported.
Each extracted proof is rechecked in this new thin dependency closure. -/
noncomputable section
namespace AdS5CFT4.Localization.VacuumStripMath
open Real Set MeasureTheory Filter
open scoped Topology

/- StripRTCalibration; old source SHA-256 b611cc92bfc438627b54c53797c86528e91ff7aaa4f4cc8c6b69fde6dd27b87d -/
def pullbackMetric (z p:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![(1+p^2)/z^2,0;0,1/z^2]
def areaDensity (z p:ℝ):ℝ:=sqrt (pullbackMetric z p).det

theorem induced_area {z:ℝ}(zp:0<z)(p:ℝ):areaDensity z p=sqrt (1+p^2)/z^2:=by
  unfold areaDensity pullbackMetric;rw [Matrix.det_fin_two]
  change sqrt ((1+p^2)/z^2*(1/z^2)-0*0)=_
  simp only [mul_zero,sub_zero]
  rw [show (1+p^2)/z^2*(1/z^2)=(1+p^2)/(z^2)^2 by ring]
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (sq_nonneg _)]

def turnSlope (t:ℝ):ℝ:=t^2/sqrt (1-t^4)
def counterDensity (t p:ℝ):ℝ:=(sqrt (1+p^2)-1)/t^2
def calibrationDensity (t:ℝ):ℝ:= -t^2/(1+sqrt (1-t^4))

theorem turnPositive {t:ℝ}(h:t∈Ioo (0:ℝ) 1):0<1-t^4:=sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (by norm_num))
theorem turnSlope_nonneg (t:ℝ):0≤turnSlope t:=by unfold turnSlope;positivity

theorem calibration_point {q:ℝ}(q0:0≤q)(q1:q≤1)(p:ℝ):
    sqrt (1-q^2)+q*p≤sqrt (1+p^2):=by
  have s0:0≤1-q^2:=by nlinarith [mul_nonneg q0 (sub_nonneg.mpr q1)]
  have s:=Real.sq_sqrt s0
  have r:=Real.sq_sqrt (show 0≤1+p^2 by positivity)
  by_cases h:0≤sqrt (1-q^2)+q*p
  · apply (sq_le_sq₀ h (sqrt_nonneg _)).mp
    nlinarith [sq_nonneg (sqrt (1-q^2)*p-q)]
  · exact (le_of_not_ge h).trans (sqrt_nonneg _)

theorem calibration_renorm {t:ℝ}(ht:t∈Ioo (0:ℝ) 1)(p:ℝ):
    calibrationDensity t+p≤counterDensity t p:=by
  have q1:t^2≤1:=pow_le_one₀ ht.1.le ht.2.le
  have ca:=calibration_point (sq_nonneg t) q1 p
  rw [show (t^2)^2=t^4 by ring] at ca
  have he:calibrationDensity t=(sqrt (1-t^4)-1)/t^2:=by
    unfold calibrationDensity
    have s:=Real.sq_sqrt (turnPositive ht).le
    field_simp [ht.1.ne',show (1+sqrt (1-t^4))≠0 by positivity];nlinarith
  rw [he];unfold counterDensity
  rw [show (sqrt (1-t^4)-1)/t^2+p=(sqrt (1-t^4)-1+t^2*p)/t^2 by field_simp [ht.1.ne'] <;> ring]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)

theorem slope_momentum {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    turnSlope t/(sqrt (1+turnSlope t^2))=t^2:=by
  have d:0<sqrt (1-t^4):=sqrt_pos.mpr (turnPositive ht)
  have h:sqrt (1+turnSlope t^2)=1/sqrt (1-t^4):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (one_div_pos.mpr d).le).mp
    rw [sq_sqrt (by positivity),div_pow,one_pow,sq_sqrt (turnPositive ht).le]
    unfold turnSlope;rw [div_pow,sq_sqrt (turnPositive ht).le];field_simp [(turnPositive ht).ne'];ring
  rw [h];unfold turnSlope;field_simp [d.ne']

theorem calibration_saturates {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    calibrationDensity t+turnSlope t=counterDensity t (turnSlope t):=by
  have q:0<sqrt (1-t^4):=sqrt_pos.mpr (turnPositive ht)
  have s:=Real.sq_sqrt (turnPositive ht).le
  have h:sqrt (1+turnSlope t^2)=1/sqrt (1-t^4):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (one_div_pos.mpr q).le).mp
    rw [sq_sqrt (by positivity),div_pow,one_pow,sq_sqrt (turnPositive ht).le]
    unfold turnSlope;rw [div_pow,sq_sqrt (turnPositive ht).le];field_simp [(turnPositive ht).ne'];ring
  unfold calibrationDensity counterDensity;rw [h];unfold turnSlope
  field_simp [q.ne',ht.1.ne',show (1+sqrt (1-t^4))≠0 by positivity]
  nlinarith [congrArg (fun x:ℝ=>x*t^4) s]

/- StripRTIntegral; old source SHA-256 91e691d88da6f0a8fe714d7bbd6e4820e2961436473e7a48d52a363c6713de98 -/
def widthConstant:ℝ:=∫t in Ioo (0:ℝ) 1,turnSlope t
def calPrimitive (t:ℝ):ℝ:=-t^3/(1+sqrt (1-t^4))

theorem slope_integrable:IntegrableOn turnSlope (Ioo (0:ℝ) 1):=by
  have h:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2:=h.comp_sub_left 1
  norm_num at h2
  replace h2:=h2.symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h2
  apply h2.mono' (by unfold turnSlope;apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have d:0<1-t:=sub_pos.mpr ht.2
  have ee:0<sqrt (1-t^4):=sqrt_pos.mpr (turnPositive ht)
  have q:t^2≤1:=pow_le_one₀ ht.1.le ht.2.le
  have p:t^4≤t:=by
    have h:=pow_le_one₀ (n:=3) ht.1.le ht.2.le
    calc t^4=t*t^3:=by ring
         _≤t*1:=mul_le_mul_of_nonneg_left h ht.1.le
         _=t:=mul_one _
  have dd:sqrt (1-t)≤sqrt (1-t^4):=sqrt_le_sqrt (by linarith)
  unfold turnSlope
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg d.le,←Real.sqrt_eq_rpow]
  exact (div_le_div_of_nonneg_right q ee.le).trans (by simpa [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr d) dd)

theorem calibration_cont:Continuous calibrationDensity:=by
  unfold calibrationDensity
  exact (continuous_id.pow 2 |>.neg).div (continuous_const.add ((continuous_const.sub (continuous_id.pow 4)).sqrt)) (fun x=>by exact (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)).ne')
theorem calibration_integrable:IntegrableOn calibrationDensity (Ioo (0:ℝ) 1):=
  (calibration_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
theorem primitive_cont:Continuous calPrimitive:=by
  unfold calPrimitive
  exact (continuous_id.pow 3 |>.neg).div (continuous_const.add ((continuous_const.sub (continuous_id.pow 4)).sqrt)) (fun x=>by exact (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)).ne')

theorem calPrimitive_eq {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    calPrimitive t=(sqrt (1-t^4)-1)/t:=by
  have s:=Real.sq_sqrt (turnPositive ht).le
  unfold calPrimitive
  field_simp [ht.1.ne',show 1+sqrt (1-t^4)≠0 by positivity];nlinarith

theorem calPrimitive_derivative {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt calPrimitive (-calibrationDensity t-2*turnSlope t) t:=by
  have h:=turnPositive ht
  have d:HasDerivAt (fun x:ℝ=>sqrt (1-x^4)) (-(4*t^3)/(2*sqrt (1-t^4))) t:=by
    have a:=((hasDerivAt_id' t).fun_pow 4).const_sub 1
    convert (a.sqrt h.ne') using 1 <;>ring
  have p:=((d.sub_const 1).fun_div (hasDerivAt_id' t) ht.1.ne')
  have eq:calPrimitive=ᶠ[𝓝 t] fun x=>(sqrt (1-x^4)-1)/x:=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx;exact calPrimitive_eq hx
  apply (p.congr_of_eventuallyEq eq).congr_deriv
  rw [show calibrationDensity t=(sqrt (1-t^4)-1)/t^2 by
    unfold calibrationDensity;field_simp [ht.1.ne',show 1+sqrt (1-t^4)≠0 by positivity];nlinarith [Real.sq_sqrt h.le]]
  unfold turnSlope
  field_simp [ht.1.ne',(sqrt_pos.mpr h).ne'] <;> ring

theorem integral_calibration:
    (∫t in Ioo (0:ℝ) 1,calibrationDensity t)=1-2*widthConstant:=by
  have si:=slope_integrable
  have ci:=calibration_integrable
  have d:IntervalIntegrable (fun x=>-calibrationDensity x-2*turnSlope x) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact ci.neg.sub (si.const_mul 2)
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one primitive_cont.continuousOn (fun x hx=>calPrimitive_derivative hx) d
  have cs:IntervalIntegrable calibrationDensity volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ci
  have ss:IntervalIntegrable turnSlope volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 si
  have es:(∫x in (0:ℝ)..1, -calibrationDensity x-2*turnSlope x)=(∫x in (0:ℝ)..1,-calibrationDensity x)-(∫x in (0:ℝ)..1,2*turnSlope x):=
    intervalIntegral.integral_sub (f:=fun x=> -calibrationDensity x) (g:=fun x=>2*turnSlope x) cs.neg (ss.const_mul 2)
  rw [es,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at eq
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at eq
  unfold calPrimitive at eq;norm_num at eq
  unfold widthConstant;linarith

theorem widthConstant_pos:0<widthConstant:=by
  unfold widthConstant
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall turnSlope_nonneg) slope_integrable).2
  have h:Ioo (0:ℝ) 1⊆Function.support turnSlope:=by
    intro t ht;exact (div_pos (sq_pos_of_pos ht.1) (sqrt_pos.mpr (turnPositive ht))).ne'
  have eq:Function.support turnSlope ∩ Ioo (0:ℝ) 1=Ioo (0:ℝ) 1:=inter_eq_right.mpr h
  rw [eq,Real.volume_Ioo];norm_num

/- StripRTMinimum; old source SHA-256 7ed33b40b2ba0d70fb7f9f5b01562c1cb51c5d9aa22a9b9cf7dab85891e3e157 -/
def branchWidth (p:ℝ→ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,p t
def branchArea (p:ℝ→ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,counterDensity t (p t)
def stripWidth (Z:ℝ)(p q:ℝ→ℝ):ℝ:=Z*(branchWidth p+branchWidth q)
def stripArea (Z:ℝ)(p q:ℝ→ℝ):ℝ:=(branchArea p+branchArea q-2)/Z

def admissible (p:ℝ→ℝ):Prop:=IntegrableOn p (Ioo (0:ℝ) 1) ∧
  IntegrableOn (fun t=>counterDensity t (p t)) (Ioo (0:ℝ) 1)

theorem branch_bound {p:ℝ→ℝ}(hp:admissible p):
    1-2*widthConstant+branchWidth p≤branchArea p:=by
  have h:=integral_mono_ae (calibration_integrable.add hp.1) hp.2
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact calibration_renorm ht (p t))
  change (∫x in Ioo (0:ℝ) 1,calibrationDensity x+p x)≤_ at h
  rw [integral_add calibration_integrable hp.1,integral_calibration] at h
  exact h

theorem slope_admissible:admissible turnSlope:=by
  refine ⟨slope_integrable,?_⟩
  apply (calibration_integrable.add slope_integrable).congr_fun _ measurableSet_Ioo
  intro t ht;exact calibration_saturates ht

theorem exact_branch_area:branchArea turnSlope=1-widthConstant:=by
  have h:(∫t in Ioo (0:ℝ) 1,counterDensity t (turnSlope t))=
    ∫t in Ioo (0:ℝ) 1,calibrationDensity t+turnSlope t:=by
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht;exact (calibration_saturates ht).symm
  unfold branchArea;rw [h,integral_add calibration_integrable slope_integrable,integral_calibration]
  unfold widthConstant;ring

theorem depth_bound {Z:ℝ}(zp:0<Z){p q:ℝ→ℝ}(hp:admissible p)(hq:admissible q):
    stripWidth Z p q/Z^2-4*widthConstant/Z≤stripArea Z p q:=by
  have lp:=branch_bound hp;have lq:=branch_bound hq
  unfold stripWidth stripArea
  apply (mul_le_mul_iff_right₀ zp).mp
  field_simp [zp.ne'];linarith

theorem strip_global_min {Z ℓ:ℝ}(zp:0<Z)(lp:0<ℓ){p q:ℝ→ℝ}
    (hp:admissible p)(hq:admissible q)(w:stripWidth Z p q=ℓ):
    -4*widthConstant^2/ℓ≤stripArea Z p q:=by
  have b:=depth_bound zp hp hq
  rw [w] at b
  apply le_trans _ b
  have hs:0≤(ℓ-2*widthConstant*Z)^2:=sq_nonneg _
  apply (mul_le_mul_iff_right₀ (mul_pos lp (sq_pos_of_pos zp))).mp
  field_simp [lp.ne',zp.ne'];nlinarith

def optimalDepth (ℓ:ℝ):ℝ:=ℓ/(2*widthConstant)

theorem exact_strip_min {ℓ:ℝ}(lp:0<ℓ):
    0<optimalDepth ℓ ∧ stripWidth (optimalDepth ℓ) turnSlope turnSlope=ℓ ∧
    stripArea (optimalDepth ℓ) turnSlope turnSlope= -4*widthConstant^2/ℓ:=by
  have cp:=widthConstant_pos
  refine ⟨by unfold optimalDepth;positivity,?_,?_⟩
  · unfold optimalDepth stripWidth branchWidth
    change ℓ/(2*widthConstant)*(widthConstant+widthConstant)=ℓ
    field_simp [cp.ne'];ring
  · unfold optimalDepth stripArea
    rw [exact_branch_area];field_simp [cp.ne',lp.ne'];ring

def profile (t:ℝ):ℝ:=∫s in (0:ℝ)..t,turnSlope s

theorem profile_endpoints:profile 0=0 ∧ profile 1=widthConstant:=by
  constructor
  · simp [profile]
  · unfold profile widthConstant
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem profile_derivative {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt profile (turnSlope t) t:=by
  have hcont:ContinuousAt turnSlope t:=by unfold turnSlope;fun_prop (disch:=exact (sqrt_pos.mpr (turnPositive ht)).ne')
  have H:IntervalIntegrable turnSlope volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 slope_integrable
  have hloc:IntervalIntegrable turnSlope volume 0 t:=H.mono_set (by rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc le_rfl ht.2.le)
  apply intervalIntegral.integral_hasDerivAt_right hloc
  · apply MeasureTheory.StronglyMeasurable.stronglyMeasurableAtFilter;apply Measurable.stronglyMeasurable;unfold turnSlope;fun_prop
  · exact hcont

/- StripRTGamma; old source SHA-256 7ea5ccd0681c2aebd9ae1ecbfa39fe0272f105ec7e429076f88c0c00bc124b46 -/
def betaWeight (x:ℝ):ℝ:=x^(-(1/4:ℝ))*(1-x)^(-(1/2:ℝ))

theorem beta_substitution:
    4*widthConstant=∫t in Ioo (0:ℝ) 1,betaWeight t:=by
  have e:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f:=fun t:ℝ=>t^4) (f':=fun t=>4*t^3) (g:=betaWeight) (a:=0) (b:=1)
    (by fun_prop) (fun t _=>by simpa using (hasDerivAt_id' t).fun_pow 4)
    (fun t ht=>by
      have h:0<t:=by simpa using ht.1
      positivity)
  simp only [zero_pow (by decide : 4≠0),one_pow] at e
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at e
  have id:(∫t in Ioo (0:ℝ) 1,(betaWeight ∘ fun t:ℝ=>t^4) t*(4*t^3))=∫t in Ioo (0:ℝ) 1,4*turnSlope t:=by
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht
    dsimp [betaWeight,Function.comp_def]
    rw [←Real.rpow_natCast_mul ht.1.le,show ((4:ℕ):ℝ)*(-(1/4:ℝ))= -1 by norm_num,Real.rpow_neg_one,
      Real.rpow_neg (turnPositive ht).le,←Real.sqrt_eq_rpow]
    unfold turnSlope;field_simp [ht.1.ne',(sqrt_pos.mpr (turnPositive ht)).ne'] <;> ring
  rw [id,integral_const_mul] at e
  exact e

theorem beta_weight_complex:
    ((∫t in Ioo (0:ℝ) 1,betaWeight t):ℂ)=Complex.betaIntegral (3/4) (1/2):=by
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo;intro t ht
  change ((betaWeight t:ℝ):ℂ)=_
  unfold betaWeight
  rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
  push_cast
  norm_num

theorem width_gamma:
    widthConstant=Real.sqrt Real.pi*Real.Gamma (3/4)/Real.Gamma (1/4):=by
  have e:=beta_weight_complex
  have e1:(∫t in Ioo (0:ℝ) 1,(betaWeight t:ℂ))=Complex.ofReal (∫t in Ioo (0:ℝ) 1,betaWeight t):=integral_ofReal
  have E0:Complex.ofReal (4*widthConstant)=Complex.betaIntegral (3/4) (1/2):=by
    rw [beta_substitution];exact e1.symm.trans e
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)] at E0
  have ec:(4*(widthConstant:ℂ))=
      Complex.Gamma (3/4)*Complex.Gamma (1/2)/Complex.Gamma (5/4):=by
    push_cast at E0
    convert E0 using 1 <;>norm_num
  have E:=congrArg Complex.re ec
  rw [show (3/4:ℂ)=((3/4:ℝ):ℂ) by norm_num,
    show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
    show (5/4:ℂ)=((5/4:ℝ):ℂ) by norm_num,
    Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,←Complex.ofReal_mul,←Complex.ofReal_div] at E
  have H:4*widthConstant=Real.Gamma (3/4)*Real.Gamma (1/2)/Real.Gamma (5/4):=by simpa [Complex.mul_re] using E
  have g:Real.Gamma (5/4)=(1/4)*Real.Gamma (1/4):=by
    rw [show (5/4:ℝ)=1/4+1 by norm_num,Real.Gamma_add_one (by norm_num)]
  rw [Real.Gamma_one_half_eq,g] at H
  have nz:Real.Gamma (1/4)≠0:=(Real.Gamma_pos_of_pos (by norm_num)).ne'
  apply (mul_left_cancel₀ (by norm_num : (4:ℝ)≠0))
  rw [H];field_simp [nz] <;> ring

/- StripRTCutoff; old source SHA-256 f1a81b33332429bc72f4332e1b37da84a7f185a3d8508bdbdef815ef8894c7e4 -/
def cutBranch (p:ℝ→ℝ)(ε:ℝ):ℝ:=(∫t in ε..1,areaDensity t (p t))-1/ε

theorem regulated_branch_exact {p:ℝ→ℝ}(hp:admissible p){ε:ℝ}(he:ε∈Ioo (0:ℝ) 1):
    cutBranch p ε= (∫t in ε..1,counterDensity t (p t))-1:=by
  have ci:IntervalIntegrable (fun t=>counterDensity t (p t)) volume ε 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le]
    exact hp.2.mono_set (Ioo_subset_Ioo he.1.le le_rfl)
  have ic:IntervalIntegrable (fun t:ℝ=>1/t^2) volume ε 1:=
    ((continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>by rw [uIcc_of_le he.2.le] at ht;exact pow_ne_zero 2 (he.1.trans_le ht.1).ne')).intervalIntegrable)
  have area:(∫t in ε..1,areaDensity t (p t))=∫t in ε..1,counterDensity t (p t)+1/t^2:=by
    apply intervalIntegral.integral_congr
    intro t ht;rw [uIcc_of_le he.2.le] at ht
    change areaDensity t (p t)=counterDensity t (p t)+1/t^2
    rw [induced_area (he.1.trans_le ht.1)];unfold counterDensity;ring
  have invI:(∫t in ε..1,1/t^2)=1/ε-1:=by
    have de(t:ℝ)(ht:t∈Ioo ε 1):HasDerivAt (fun x:ℝ=> -1/x) (1/t^2) t:=by
      have hn:(t:ℝ)≠0:=(he.1.trans ht.1).ne'
      convert (hasDerivAt_const t (-1:ℝ)).fun_div (hasDerivAt_id' t) hn using 1 <;>ring
    have c:ContinuousOn (fun x:ℝ=> -1/x) (Icc ε 1):=
      continuousOn_const.div continuousOn_id (fun t ht=>(he.1.trans_le ht.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le c de ic]
    ring
  unfold cutBranch;rw [area,intervalIntegral.integral_add ci ic,invI];ring

theorem regulated_branch_limit {p:ℝ→ℝ}(hp:admissible p):
    Tendsto (cutBranch p) (𝓝[>]0) (𝓝 (branchArea p-1)):=by
  let g:=fun t=>counterDensity t (p t)
  have ci:IntegrableOn g (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioo];exact hp.2
  have h:=intervalIntegral.continuousOn_primitive_interval_left ci
  have h0:0∈uIcc (0:ℝ) 1:=left_mem_uIcc
  have T:ContinuousWithinAt (fun e=>∫t in e..1,g t) (Icc (0:ℝ) 1) 0:=by simpa [uIcc_of_le zero_le_one] using h 0 h0
  have L:Tendsto (fun e=>∫t in e..1,g t) (𝓝[>]0) (𝓝 (∫t in (0:ℝ)..1,g t)):=by
    apply T.tendsto.mono_left
    apply nhdsWithin_le_iff.mpr
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ⟨ht.le,ht'.le⟩
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at L
  have l:=L.sub_const 1
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact (regulated_branch_exact hp ⟨ht,ht'⟩).symm

/- StripRTPhysicalCutoff; old source SHA-256 8dd2cc3fcb3e0b649609ab1a2251060293ccdbae22a3b59f05ac3899fd3b094f -/
def physicalCut (Z:ℝ)(p:ℝ→ℝ)(δ:ℝ):ℝ:=
    (∫z in δ..Z,areaDensity z (p (z/Z)))-1/δ

theorem physicalCut_scaling {Z δ:ℝ}(hz:0<Z)(hd:δ∈Ioo 0 Z)(p:ℝ→ℝ):
    physicalCut Z p δ=cutBranch p (δ/Z)/Z:=by
  have eq:(∫z in δ..Z,areaDensity z (p (z/Z)))=
      ∫z in δ..Z,(1/Z^2)*areaDensity (z/Z) (p (z/Z)):=by
    apply intervalIntegral.integral_congr
    intro z ht
    rw [uIcc_of_le hd.2.le] at ht
    have hp:0<z:=hd.1.trans_le ht.1
    change areaDensity z (p (z/Z))= (1/Z^2)*areaDensity (z/Z) (p (z/Z))
    rw [induced_area hp,induced_area (div_pos hp hz)]
    field_simp [hp.ne',hz.ne'] <;> ring
  rw [physicalCut,eq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t=>areaDensity t (p t)) hz.ne',
    div_self hz.ne',smul_eq_mul]
  unfold cutBranch
  field_simp [hz.ne',hd.1.ne'] <;> ring

theorem normalized_cutoff_tendsto {Z:ℝ}(hz:0<Z):
    Tendsto (fun δ:ℝ=>δ/Z) (𝓝[>]0) (𝓝[>]0):=by
  change map (fun δ:ℝ=>δ/Z) _ ≤ _
  apply Filter.map_le_iff_le_comap.mpr
  have eq:(fun δ:ℝ=>δ/Z)=(Z⁻¹ * ·):=by funext t;ring
  rw [eq,comap_mulLeft_nhdsGT_zero (inv_pos.mpr hz)]

theorem physicalCut_limit {Z:ℝ}(hz:0<Z){p:ℝ→ℝ}(hp:admissible p):
    Tendsto (physicalCut Z p) (𝓝[>]0) (𝓝 ((branchArea p-1)/Z)):=by
  have l:=((regulated_branch_limit hp).comp (normalized_cutoff_tendsto hz)).div_const Z
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds] with δ hδ hZ
  exact (physicalCut_scaling hz ⟨hδ,hZ⟩ p).symm

#print axioms strip_global_min
#print axioms width_gamma
#print axioms physicalCut_limit
end AdS5CFT4.Localization.VacuumStripMath
