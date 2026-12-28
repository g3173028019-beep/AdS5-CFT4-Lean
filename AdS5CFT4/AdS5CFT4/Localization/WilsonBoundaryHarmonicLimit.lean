import AdS5CFT4.Localization.WilsonBoundaryHarmonicPartial
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
/-! Real ordered sine-series sum by the actual finite geometric
primitive and Riemann--Lebesgue lemma. No unordered summation is
used for the L=0 physical charge tail. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Finset
open scoped Topology ComplexConjugate FourierTransform
namespace AdS5CFT4.Localization.BoundaryDressing

def tailF(φ:ℝ)(N:ℕ):ℂ:=∫t in (0:ℝ)..φ,Complex.exp (I*((N+1:ℕ)*t:ℝ))/(1-wave t)

lemma tail_decay(φ:ℝ)(P:0<φ):Tendsto (tailF φ) atTop (𝓝 0):=by
  let f:ℝ→ℂ:=(Ioc 0 φ).indicator (fun t=> (1-wave t)⁻¹)
  have N:Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have U:Tendsto (fun n:ℕ=> -(((n+1:ℕ):ℝ)/(2*π))) atTop (cocompact ℝ):=
    (tendsto_neg_atTop_atBot.comp (N.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  have H:=(Real.tendsto_integral_exp_smul_cocompact f).comp U
  apply H.congr'
  filter_upwards with n
  change (∫t:ℝ,𝐞 (-(t*(-(((n+1:ℕ):ℝ)/(2*π))))) • f t)=tailF φ n
  have E:(fun t:ℝ=>𝐞 (-(t*(-(((n+1:ℕ):ℝ)/(2*π))))) • f t)=
      (Ioc 0 φ).indicator (fun t=>Complex.exp (I*((n+1:ℕ)*t:ℝ))/(1-wave t)):=by
    funext t
    by_cases T:t∈Ioc 0 φ
    · simp only [f,indicator_of_mem T,Circle.smul_def,Real.fourierChar_apply,div_eq_mul_inv]
      congr 2
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      <;> ring
    · simp [f,T]
  rw [E,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le P.le]
  rfl

lemma tail_integral {φ:ℝ}(P:0<φ)(Q:φ<π)(N:ℕ):
    (∫t in (0:ℝ)..φ,(wave t^(N+1)/(1-wave t)).re)=((-1:ℂ)^(N+1)*tailF φ N).re:=by
  have C:Continuous wave:=by unfold wave;fun_prop
  have J:IntervalIntegrable (fun t:ℝ=>wave t^(N+1)/(1-wave t)) volume 0 φ:=by
    apply ContinuousOn.intervalIntegrable
    exact (C.pow _).continuousOn.div ((continuous_const.sub C).continuousOn)
      (fun t T=>by rw [uIcc_of_le P.le] at T;exact sub_ne_zero.mpr (wave_ne_one T.1 (T.2.trans_lt Q)).symm)
  have B:Integrable (fun t:ℝ=>wave t^(N+1)/(1-wave t)) (volume.restrict (Ioc 0 φ)):=by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le P.le).mp J
  have E:=integral_re B
  simp only [RCLike.re_to_complex] at E
  rw [intervalIntegral.integral_of_le P.le,E]
  unfold tailF
  rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le P.le]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [wave_pow,mul_div_assoc]

theorem harmonic_ordered_limit {φ:ℝ}(P:0<φ)(Q:φ<π):
    Tendsto (fun N:ℕ=>harmonicPartial N φ) atTop (𝓝 (-φ/2)):=by
  have H:Tendsto (fun N:ℕ=>(-1:ℂ)^(N+1)*tailF φ N) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have T:=tendsto_norm.comp (tail_decay φ P)
    simp only [norm_zero] at T
    apply T.congr'
    exact Eventually.of_forall (fun n=>by simp [norm_mul, norm_pow])
  have T:=Complex.continuous_re.continuousAt.tendsto.comp H
  simp only [Complex.zero_re] at T
  have U:=tendsto_const_nhds (x:= -φ/2) |>.sub T
  simpa only [sub_zero,Function.comp_def] using (U.congr' (Eventually.of_forall
    (fun n=>by rw [harmonic_partial_split P Q,tail_integral P Q];rfl)))

#print axioms harmonic_ordered_limit
end AdS5CFT4.Localization.BoundaryDressing
