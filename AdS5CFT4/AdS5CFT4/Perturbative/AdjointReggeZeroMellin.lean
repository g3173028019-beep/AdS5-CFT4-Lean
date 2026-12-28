import AdS5CFT4.Perturbative.AdjointReggeLogProduct
import AdS5CFT4.Perturbative.BFKLSpectralPeriods
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The true zero-azimuthal Fourier-Mellin transform of the two-loop
leading-log 6-point Mandelstam remainder. The radial exponential tower
is integrated on the positive logarithmic radius with proved absolute
summability of its actual integral norms. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real MeasureTheory Set Filter

def freq(n:ℕ):ℝ:=n+1
def radial(n:ℕ)(x:ℝ):ℝ:=2*exp (-2*freq n*x)/freq n^2
def radialCos(n:ℕ)(ν x:ℝ):ℝ:=radial n x*cos (2*ν*x)
def kernelZero(n:ℕ)(ν:ℝ):ℝ:=1/(freq n*(freq n^2+ν^2))
def spectrumZero(ν:ℝ):ℝ:=∑'n,2*kernelZero n ν

theorem freq_pos(n:ℕ):0<freq n:=by unfold freq;positivity

theorem actual_radial_eq(n:ℕ)(x:ℝ):2*coeff (exp (-x)) n^2=radial n x:=by
  unfold coeff radial freq
  rw [div_pow,mul_pow,show ((-1:ℝ)^n)^2=1 by rw [←pow_mul,mul_comm,pow_mul];norm_num,
    one_mul,←pow_mul,←Real.exp_natCast_mul]
  push_cast
  ring_nf
  <;>simp

theorem radial_L1(n:ℕ):IntegrableOn (radial n) (Ioi 0):=by
  have A:=integrableOn_exp_mul_Ioi (show -2*freq n<0 by linarith [freq_pos n]) 0
  have E:radial n=fun x=> (2/freq n^2)*exp ((-2*freq n)*x):=by funext x;unfold radial;ring
  rw [E];exact A.const_mul _

theorem radial_period(n:ℕ):(∫x in Ioi 0,radial n x)=1/freq n^3:=by
  have E:radial n=fun x=> (2/freq n^2)*exp ((-2*freq n)*x):=by funext x;unfold radial;ring
  rw [E,integral_const_mul,integral_exp_mul_Ioi (show -2*freq n<0 by linarith [freq_pos n])]
  field_simp [(freq_pos n).ne']
  <;>simp [Real.exp_zero]

theorem radial_cos_L1(n:ℕ)(ν:ℝ):IntegrableOn (radialCos n ν) (Ioi 0):=by
  have A:=Regge.damped_cos (show 0<2*freq n by positivity [freq_pos n]) (2*ν)
  have E:radialCos n ν=fun x=> (2/freq n^2)*(exp (-(2*freq n)*x)*cos (2*ν*x)):=by
    funext x;unfold radialCos radial;ring
  rw [E];exact A.1.const_mul _

theorem radial_cos_period(n:ℕ)(ν:ℝ):(∫x in Ioi 0,radialCos n ν x)=kernelZero n ν:=by
  have A:=Regge.damped_cos (show 0<2*freq n by positivity [freq_pos n]) (2*ν)
  have E:radialCos n ν=fun x=> (2/freq n^2)*(exp (-(2*freq n)*x)*cos (2*ν*x)):=by
    funext x;unfold radialCos radial;ring
  rw [E,integral_const_mul,A.2]
  unfold kernelZero
  have F:=freq_pos n
  field_simp [F.ne',show freq n^2+ν^2≠0 by positivity]
  <;>ring

theorem absolute_radial_sums(ν:ℝ):Summable fun n=>∫x in Ioi 0,‖radialCos n ν x‖:=by
  have S:Summable (fun n=>1/freq n^3):=Konishi.zsum (s:=3) (by decide) |>.summable
  apply Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ S
  intro n
  rw [←radial_period n]
  apply integral_mono (radial_cos_L1 n ν).norm (radial_L1 n)
  intro x
  change ‖radial n x*cos (2*ν*x)‖≤radial n x
  have R:0≤radial n x:=by unfold radial;positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg R]
  exact mul_le_of_le_one_right R (abs_cos_le_one _)

theorem kernelZero_pos(n:ℕ)(ν:ℝ):0<kernelZero n ν:=by
  unfold kernelZero;positivity [freq_pos n]

theorem true_half_transform(ν:ℝ):
    IntegrableOn (fun x=>avg (logProduct x)*cos (2*ν*x)) (Ioi 0) ∧
    (∫x in Ioi 0,avg (logProduct x)*cos (2*ν*x))=∑'n,kernelZero n ν:=by
  have E:(fun x=>∑'n,radialCos n ν x)=ᵐ[volume.restrict (Ioi 0)]
      (fun x=>avg (logProduct x)*cos (2*ν*x)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x X
    have A:=actual_product_mean X
    simp_rw [actual_radial_eq] at A
    rw [A,←tsum_mul_right]
    rfl
  have S:=hasSum_integral_of_summable_integral_norm (fun n=>radial_cos_L1 n ν) (absolute_radial_sums ν)
  have T:(∫x in Ioi 0,avg (logProduct x)*cos (2*ν*x))=∑'n,kernelZero n ν:=by
    rw [←integral_congr_ae E,←S.tsum_eq]
    simp_rw [radial_cos_period]
  have H:Summable (fun n=>kernelZero n ν):=by simpa only [radial_cos_period] using S.summable
  refine ⟨?_,T⟩
  apply Integrable.of_integral_ne_zero
  rw [T]
  exact (lt_of_lt_of_le (kernelZero_pos 0 ν) (H.le_tsum 0 (fun n _=>(kernelZero_pos n ν).le))).ne'

theorem folded_transform(ν:ℝ):
    (∫x:ℝ,avg (logProduct |x|)*cos (2*ν*x))=spectrumZero ν:=by
  have E:(fun x:ℝ=>avg (logProduct |x|)*cos (2*ν*x))=
      fun x=>avg (logProduct |x|)*cos (2*ν*|x|):=by
    funext x;by_cases X:0≤x
    · rw [abs_of_nonneg X]
    · rw [abs_of_neg (lt_of_not_ge X),show 2*ν*(-x)= -(2*ν*x) by ring,cos_neg]
  rw [E,integral_comp_abs (f:=fun x=>avg (logProduct x)*cos (2*ν*x)),(true_half_transform ν).2]
  unfold spectrumZero
  rw [tsum_mul_left]

theorem folded_L1(ν:ℝ):Integrable (fun x:ℝ=>avg (logProduct |x|)*cos (2*ν*x)):=by
  have S:=hasSum_integral_of_summable_integral_norm (fun n=>radial_cos_L1 n ν) (absolute_radial_sums ν)
  have H:Summable (fun n=>kernelZero n ν):=by simpa only [radial_cos_period] using S.summable
  apply Integrable.of_integral_ne_zero
  rw [folded_transform,spectrumZero,tsum_mul_left]
  have P:=H.le_tsum 0 (fun n _=>(kernelZero_pos n ν).le)
  have Q:=kernelZero_pos 0 ν
  linarith

#print axioms true_half_transform
#print axioms folded_transform
#print axioms folded_L1
end AdS5CFT4.Perturbative.AdjointRegge
