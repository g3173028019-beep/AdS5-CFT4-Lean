import AdS5CFT4.Protected.ScalarKLRetardedPVWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Real timelike boundary value: subtract the local constant
at the pole on a genuinely symmetric finite interval. The
constant's exact real log antiderivative gives zero, and the
remaining actual integrand is absolutely bounded through the
pole by the true local Lipschitz estimate. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real Complex Set Filter MeasureTheory
open scoped Topology

def realKernel(e x:ℝ):ℝ:=x/(x^2+e^2)
def poleConstant(n:ℕ)(d M s:ℝ):ℝ→ℝ:=(poleWindow s).indicator (fun _=>spectralWeight n d M s)
def poleSubtract(n:ℕ)(d M s μ:ℝ):ℝ:=spectralWeight n d M μ-poleConstant n d M s μ
def pvRemainder(n:ℕ)(d M s e μ:ℝ):ℝ:=poleSubtract n d M s μ*realKernel e (μ-s)
def pvCore(n:ℕ)(d M s μ:ℝ):ℝ:=poleSubtract n d M s μ/(μ-s)
lemma constant_L1(n:ℕ)(d M s:ℝ):Integrable (poleConstant n d M s) posMeasure:=by
  have I:IntegrableOn (fun _:ℝ=>spectralWeight n d M s) (poleWindow s) volume:=integrableOn_const (by
    unfold poleWindow;rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  exact (I.integrable_indicator measurableSet_Ioo).mono_measure Measure.restrict_le_self
lemma symmetric_real_zero(n:ℕ)(d M s e:ℝ)(hs:0<s)(he:0<e):
    (∫μ,poleConstant n d M s μ*realKernel e (μ-s) ∂posMeasure)=0:=by
  have E:(fun μ=>poleConstant n d M s μ*realKernel e (μ-s))=
      (poleWindow s).indicator (fun μ=>spectralWeight n d M s*realKernel e (μ-s)):=by
    ext μ
    by_cases H:μ∈poleWindow s <;> simp [poleConstant,H]
  rw [E,integral_indicator (show MeasurableSet (poleWindow s) from measurableSet_Ioo)]
  change ∫μ:ℝ in poleWindow s,spectralWeight n d M s*realKernel e (μ-s) ∂volume.restrict (Ioi 0)=0
  rw [Measure.restrict_restrict (show MeasurableSet (poleWindow s) from measurableSet_Ioo),show poleWindow s∩Ioi 0=poleWindow s by
    apply inter_eq_left.mpr;intro μ hμ;exact (half_pos hs).trans hμ.1]
  unfold poleWindow
  rw [integral_const_mul,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (show s/2≤s+s/2 by linarith)]
  have H(μ:ℝ):HasDerivAt (fun μ:ℝ=>(1/2:ℝ)*Real.log ((μ-s)^2+e^2)) (realKernel e (μ-s)) μ:=by
    have A:HasDerivAt (fun x:ℝ=>(x-s)^2+e^2) (2*(μ-s)) μ:=by
      convert (((hasDerivAt_id μ).sub_const s).pow 2).add_const (e^2) using 1 <;> first | rfl | (ext y;rfl) | simp [id_eq]
    have B:=A.log (by positivity: (μ-s)^2+e^2≠0)
    convert B.const_mul (1/2:ℝ) using 1
    unfold realKernel;ring
  have C:Continuous (fun μ:ℝ=>realKernel e (μ-s)):=by
    unfold realKernel
    exact (continuous_id.sub continuous_const).div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      (fun x=>by change (x-s)^2+e^2≠0;positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _=>H μ) (C.intervalIntegrable _ _)]
  have Z:(s+s/2-s)^2=(s/2-s)^2:=by ring
  rw [Z,sub_self,mul_zero]
lemma cauchy_real_point(n:ℕ)(d M s e μ:ℝ):
    (coreCauchy n d M s e μ).re=spectralWeight n d M μ*realKernel e (μ-s):=by
  rw [coreCauchy,Complex.div_re,Complex.normSq_apply,den_re,den_im,Complex.ofReal_re,Complex.ofReal_im]
  unfold realKernel;ring
lemma kernel_le(e x:ℝ)(he:0<e): |x| *‖realKernel e x‖≤1:=by
  rw [realKernel,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity:0<x^2+e^2)]
  rw [←mul_div_assoc,←sq,sq_abs]
  exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg e])
def pvDominant(n:ℕ)(d M s C μ:ℝ):ℝ:=
  (poleWindow s).indicator (fun _=>C) μ+(1+(s+M)/(s/2))*spectralBase n d M μ
lemma pvDominant_L1(n:ℕ)(d M s C:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M):
    Integrable (pvDominant n d M s C) posMeasure:=by
  have I:IntegrableOn (fun _:ℝ=>C) (poleWindow s) volume:=integrableOn_const (by
    unfold poleWindow;rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  exact ((I.integrable_indicator measurableSet_Ioo).mono_measure Measure.restrict_le_self).add
    ((base_L1 n d M hd hn hM).const_mul _)
lemma pv_bound(n:ℕ)(d M s C e μ:ℝ)(hd:1<d)(hM:0<M)(hs:0<s)(hC:0≤C)(he:0<e)(hμ:0<μ)
    (HL:∀x∈poleWindow s,‖spectralWeight n d M x-spectralWeight n d M s‖≤C*‖x-s‖):
    ‖pvRemainder n d M s e μ‖≤pvDominant n d M s C μ:=by
  have Z:0<spectralBase n d M μ:=base_pos n d M μ hd hM hμ
  unfold pvDominant pvRemainder poleSubtract poleConstant
  by_cases E:μ∈poleWindow s
  · rw [indicator_of_mem E,indicator_of_mem E,norm_mul]
    calc _≤(C*‖μ-s‖)*‖realKernel e (μ-s)‖:=mul_le_mul_of_nonneg_right (HL μ E) (norm_nonneg _)
         _≤C:=by rw [mul_assoc,Real.norm_eq_abs];exact (mul_le_mul_of_nonneg_left (kernel_le e (μ-s) he) hC).trans_eq (mul_one _)
         _≤_:=le_add_of_nonneg_right (by positivity)
  · rw [indicator_of_notMem E,indicator_of_notMem E,sub_zero,zero_add,norm_mul,
      Real.norm_of_nonneg (weight_pos n d M μ hd hM hμ).le,weight_base n d M μ hM hμ,mul_assoc]
    have A:=off_window s μ hs E
    have P:0 < |μ-s|:=(half_pos hs).trans_le A
    have J:‖realKernel e (μ-s)‖≤ |μ-s|⁻¹:=by
      have H:=kernel_le e (μ-s) he
      rw [←one_div]
      apply (le_div_iff₀ P).2
      simpa only [mul_comm] using H
    have K:(μ+M)* |μ-s|⁻¹≤1+(s+M)/(s/2):=by
      rw [←div_eq_mul_inv]
      apply (div_le_iff₀ P).2
      have U:=mul_le_mul_of_nonneg_left A (show 0≤(s+M)/(s/2) by positivity)
      have V:((s+M)/(s/2))*(s/2)=s+M:=by field_simp [show s/2≠0 by positivity]
      rw [V] at U
      linarith [le_abs_self (μ-s)]
    calc _≤spectralBase n d M μ*((μ+M)* |μ-s|⁻¹):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J (by positivity)) Z.le
         _≤spectralBase n d M μ*(1+(s+M)/(s/2)):=mul_le_mul_of_nonneg_left K Z.le
         _=_:=mul_comm _ _
#print axioms symmetric_real_zero
#print axioms pv_bound
end AdS5CFT4.Protected.ScalarKL
