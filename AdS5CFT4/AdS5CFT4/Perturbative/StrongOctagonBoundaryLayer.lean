import AdS5CFT4.Perturbative.StrongOctagonLimits
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Actual first-order boundary layer of the regular eight-cusp
remainder. The pointwise mass derivative of the rational
kernel is zero, yet the p~l region contributes a finite term.
Its scaled Cauchy measure is evaluated before taking the limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StrongOctagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.Octagon (logistic logistic_cont logistic_bound expMoment_L1)
open scoped Topology Interval

theorem F_gap(a b:ℝ)(H:a≤b):F a-F b≤(b-a)*exp (-a):=by
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun x _=>F_jet x) (logistic_cont.neg.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg] at J
  have Q:=intervalIntegral.integral_mono_on (μ:=volume) H (logistic_cont.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b) (g:=fun _=>exp (-a)) (fun x X=>
      (logistic_bound x).trans (exp_le_exp.mpr (neg_le_neg X.1)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at Q
  linarith

theorem E_gap(l p:ℝ)(L:0≤l)(P:0≤p):E l p-p≤l:=by
  have A:sqrt (p^2+l^2)^2=p^2+l^2:=sq_sqrt (by positivity)
  unfold E
  nlinarith [sqrt_nonneg (p^2+l^2),mul_nonneg P L]

theorem E_gap_exact(l p:ℝ)(P:0<p):E l p-p=l^2/(E l p+p):=by
  have A:0<E l p+p:=by unfold E;positivity
  apply (eq_div_iff A.ne').mpr
  unfold E
  nlinarith [sq_sqrt (by positivity:0≤p^2+l^2)]

def energyLoss(l p:ℝ):ℝ:=(F p-F (E l p))/l

theorem energyLoss_bound(l p:ℝ)(L:0<l)(P:0<p):
    0≤energyLoss l p ∧ energyLoss l p≤exp (-p):=by
  unfold energyLoss
  constructor
  · exact div_nonneg (sub_nonneg.mpr (F_anti (E_ge l p P.le))) L.le
  · apply (div_le_iff₀ L).mpr
    calc
      _≤(E l p-p)*exp (-p):=F_gap p (E l p) (E_ge l p P.le)
      _≤l*exp (-p):=mul_le_mul_of_nonneg_right (E_gap l p L.le P.le) (exp_pos _).le
      _=_:=mul_comm _ _

theorem energyLoss_meas(l:ℝ):Measurable (energyLoss l):=by
  unfold energyLoss E
  have C:Continuous (fun p:ℝ=>sqrt (p^2+l^2)):=
    continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  exact (F_cont.measurable.sub (F_cont.comp C).measurable).div measurable_const

theorem energyLoss_L1(l:ℝ)(L:0<l):IntegrableOn (energyLoss l) (Ioi 0):=by
  have A:IntegrableOn (fun x:ℝ=>exp (-x)) (Ioi 0):=by simpa using expMoment_L1 0
  apply A.mono' (energyLoss_meas l).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
  rw [Real.norm_of_nonneg (energyLoss_bound l p L P).1]
  exact (energyLoss_bound l p L P).2

theorem energyLoss_point(p:ℝ)(P:0<p):
    Tendsto (fun l:ℝ=>energyLoss l p) (𝓝[>] 0) (𝓝 0):=by
  have U:Tendsto (fun l:ℝ=>l*(exp (-p)/p)) (𝓝[>] 0) (𝓝 0):=by
    have A:ContinuousAt (fun l:ℝ=>l*(exp (-p)/p)) 0:=(continuous_id.mul continuous_const).continuousAt
    simpa only [zero_mul] using A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply squeeze_zero' _ _ U
  · filter_upwards [self_mem_nhdsWithin] with l L
    exact (energyLoss_bound l p L P).1
  · filter_upwards [self_mem_nhdsWithin] with l L
    have A:0<l:=L
    have En:0<E l p+p:=by unfold StrongOctagon.E;positivity
    have Q:p≤E l p+p:=by unfold StrongOctagon.E; linarith [sqrt_nonneg (p^2+l^2)]
    unfold energyLoss
    calc
      _≤(E l p-p)*exp (-p)/l:=div_le_div_of_nonneg_right (F_gap p (E l p) (E_ge l p P.le)) A.le
      _=l*(exp (-p)/(E l p+p)):=by rw [E_gap_exact l p P];field_simp [A.ne',En.ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (exp_pos _).le P Q) A.le

theorem energyLoss_integral:
    Tendsto (fun l:ℝ=>∫p in Ioi 0,energyLoss l p) (𝓝[>] 0) (𝓝 0):=by
  have A:IntegrableOn (fun x:ℝ=>exp (-x)) (Ioi 0):=by simpa using expMoment_L1 0
  have T:Tendsto (fun l:ℝ=>∫p in Ioi 0,energyLoss l p) (𝓝[>] 0) (𝓝 (∫p in Ioi (0:ℝ),(0:ℝ))) :=by
    refine tendsto_integral_filter_of_dominated_convergence (fun p=>exp (-p))
      (Eventually.of_forall fun l=>(energyLoss_meas l).aestronglyMeasurable) ?_ A ?_
    · filter_upwards [self_mem_nhdsWithin] with l L
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
      rw [Real.norm_of_nonneg (energyLoss_bound l p L P).1]
      exact (energyLoss_bound l p L P).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p P
      exact energyLoss_point p P
  simpa using T

def scaledWeight(l q:ℝ):ℝ:=F (l*sqrt (q^2+1))/(1+2*q^2)

theorem cauchyMoment:(∫q in Ioi 0,(1+2*q^2)⁻¹)=π/(2*sqrt 2):=by
  have A:=integral_comp_mul_left_Ioi (fun x:ℝ=>(1+x^2)⁻¹) 0 (sqrt_pos.mpr (by norm_num:0<(2:ℝ)))
  rw [mul_zero,smul_eq_mul,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero] at A
  have E:(fun q:ℝ=>(1+(sqrt 2*q)^2)⁻¹)=fun q=>(1+2*q^2)⁻¹:=by
    funext q;rw [mul_pow,sq_sqrt (by norm_num:0≤(2:ℝ))]
  rw [E] at A
  rw [A]
  ring

theorem cauchy_L1:IntegrableOn (fun q:ℝ=>(1+2*q^2)⁻¹) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero
  rw [cauchyMoment]
  positivity

theorem scaledWeight_meas(l:ℝ):Measurable (scaledWeight l):=by
  unfold scaledWeight
  have A:Continuous (fun q:ℝ=>l*sqrt (q^2+1)):=
    continuous_const.mul (continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
  exact (F_cont.comp A).measurable.div (by fun_prop)

theorem scaledWeight_limit:
    Tendsto (fun l:ℝ=>∫q in Ioi 0,scaledWeight l q) (𝓝[>] 0) (𝓝 (log 2*π/(2*sqrt 2))):=by
  have H: Tendsto (fun l:ℝ=>∫q in Ioi 0,scaledWeight l q) (𝓝[>] 0)
      (𝓝 (∫q in Ioi 0,(log 2)*(1+2*q^2)⁻¹)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun q=>log 2*(1+2*q^2)⁻¹)
      (Eventually.of_forall fun l=>(scaledWeight_meas l).aestronglyMeasurable) ?_
      (cauchy_L1.const_mul (log 2)) ?_
    · filter_upwards [self_mem_nhdsWithin] with l L
      filter_upwards with q
      unfold scaledWeight
      have A:0≤l*sqrt (q^2+1):=mul_nonneg (show 0<l from L).le (sqrt_nonneg _)
      have P:0<1+2*q^2:=by positivity
      rw [Real.norm_of_nonneg (div_nonneg (F_bound _).1 P.le),div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by rw [←F_zero];exact F_anti A) (inv_nonneg.mpr P.le)
    · filter_upwards with q
      have A:ContinuousAt (fun l:ℝ=>scaledWeight l q) 0:=by
        unfold scaledWeight
        exact ((F_cont.comp (continuous_id.mul continuous_const)).div_const _).continuousAt
      have B:Tendsto (fun l:ℝ=>scaledWeight l q) (𝓝[>] (0:ℝ)) (𝓝 (scaledWeight 0 q)):=
        A.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [scaledWeight,zero_mul,F_zero,div_eq_mul_inv] using B
  rw [integral_const_mul,cauchyMoment] at H
  convert H using 1;ring

#print axioms energyLoss_integral
#print axioms scaledWeight_limit
end AdS5CFT4.Perturbative.StrongOctagon
