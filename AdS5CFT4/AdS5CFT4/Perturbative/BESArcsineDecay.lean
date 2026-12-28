import AdS5CFT4.Perturbative.BESAllBesselOrderRecurrence
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Actual Bessel Fourier decay at all integer order via the
genuine cosine change of variables to an integrable arcsine
weight on (-1,1). Neither an asymptotic Bessel expansion nor
stationary phase estimates are assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set Filter
open scoped Interval Topology FourierTransform

def arcWeight(n:ℕ)(t:ℝ):ℝ:=cos ((n:ℝ)*arccos t)/√(1-t^2)
def arcCompact(n:ℕ):ℝ→ℝ:=(Ioo (-1:ℝ) 1).indicator (arcWeight n)

theorem arc_identity(n:ℕ)(θ:ℝ)(A:0<θ)(B:θ<π):
    arcWeight n (cos θ)*(-sin θ)= -cos ((n:ℝ)*θ):=by
  unfold arcWeight
  rw [arccos_cos A.le B.le,←sin_sq, sqrt_sq (sin_pos_of_pos_of_lt_pi A B).le]
  field_simp [(sin_pos_of_pos_of_lt_pi A B).ne'] <;> ring

theorem cos_der_nonpos(θ:ℝ)(T:θ∈Ioo (min 0 π) (max 0 π)):-sin θ≤0:=by
  rw [min_eq_left pi_pos.le,max_eq_right pi_pos.le] at T
  exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi T.1.le T.2.le)

theorem arcsine_interval(n:ℕ):IntervalIntegrable (arcWeight n) volume (-1) 1:=by
  have H:=intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (a:=0) (b:=π) (g:=arcWeight n) continuous_cos.continuousOn
    (fun x _=>hasDerivAt_cos x) cos_der_nonpos
  rw [cos_zero,cos_pi] at H
  apply IntervalIntegrable.symm
  apply H.mp
  apply ((show Continuous (fun θ:ℝ=> -cos ((n:ℝ)*θ)) by fun_prop).intervalIntegrable 0 π).congr_uIoo
  intro θ T
  rw [uIoo_of_le pi_pos.le] at T
  exact (arc_identity n θ T.1 T.2).symm

theorem arcCompact_L1(n:ℕ):Integrable (arcCompact n):=by
  unfold arcCompact
  apply (integrable_indicator_iff measurableSet_Ioo).2
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num:(-1:ℝ)≤1)).mp
      (arcsine_interval n)).mono_set Ioo_subset_Ioc_self

theorem weighted_cos_change(n:ℕ)(f:ℝ→ℝ):
    (∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*f (cos θ))=
      ∫t in (-1:ℝ)..1,arcWeight n t*f t:=by
  have H:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a:=0) (b:=π) (g:=fun t=>arcWeight n t*f t) continuous_cos.continuousOn
    (fun x _=>hasDerivAt_cos x) cos_der_nonpos
  rw [cos_zero,cos_pi] at H
  rw [show (∫u in (1:ℝ)..(-1),arcWeight n u*f u)=
    -(∫u in (-1:ℝ)..1,arcWeight n u*f u) by rw [intervalIntegral.integral_symm] ] at H
  have E:(∫θ in (0:ℝ)..π,(arcWeight n (cos θ)*f (cos θ))*(-sin θ))=
      ∫θ in (0:ℝ)..π,-(cos ((n:ℝ)*θ)*f (cos θ)):=by
    apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
    intro θ T
    calc
      _=(arcWeight n (cos θ)*(-sin θ))*f (cos θ):=by ring
      _=_:=by rw [arc_identity n θ T.1 T.2];ring
  change (∫θ in (0:ℝ)..π,(arcWeight n (cos θ)*f (cos θ))*(-sin θ))= _ at H
  rw [E,intervalIntegral.integral_neg] at H
  rw [←neg_inj] 
  exact H

def arcFourier(n:ℕ)(x:ℝ):ℂ:=
  ∫t:ℝ,Complex.exp ((2*x*t:ℝ)*Complex.I)*(arcCompact n t:ℂ)

theorem arcKernel_L1(n:ℕ)(x:ℝ):
    Integrable (fun t:ℝ=>Complex.exp ((2*x*t:ℝ)*Complex.I)*(arcCompact n t:ℂ)):=by
  apply ((arcCompact_L1 n).norm).mono'
  · exact (Complex.continuous_exp.comp (by fun_prop :Continuous (fun t:ℝ=>(2*x*t:ℝ)*Complex.I))).aestronglyMeasurable.mul
      ((arcCompact_L1 n).ofReal).aestronglyMeasurable
  · exact ae_of_all _ fun t=>by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real]

theorem arcFourier_re(n:ℕ)(x:ℝ):(arcFourier n x).re=
    ∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*cos (2*x*cos θ):=by
  unfold arcFourier
  have H:(∫ t:ℝ,(Complex.exp ((2*x*t:ℝ)*Complex.I)*(arcCompact n t:ℂ)).re)=
    (∫t:ℝ,Complex.exp ((2*x*t:ℝ)*Complex.I)*(arcCompact n t:ℂ)).re:=integral_re (arcKernel_L1 n x)
  rw [←H]
  have E(t:ℝ):(Complex.exp ((2*x*t:ℝ)*Complex.I)*(arcCompact n t:ℂ)).re=
      arcCompact n t*cos (2*x*t):=by
    rw [Complex.exp_mul_I]
    simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  simp_rw [E]
  rw [←intervalIntegral.integral_eq_integral_of_support_subset (a:=(-1:ℝ)) (b:=1)]
  · rw [weighted_cos_change n (fun t=>cos (2*x*t))]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t T;unfold arcCompact;simp [T,mul_comm]
  · intro t T
    by_contra H
    have Q:t∉Ioo (-1:ℝ) 1:=fun X=>H (Ioo_subset_Ioc_self X)
    exact T (by simp [arcCompact,Q])

theorem arcFourier_im(n:ℕ)(x:ℝ):(arcFourier n x).im=
    ∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*sin (2*x*cos θ):=by
  unfold arcFourier
  have H:(∫ t:ℝ,(Complex.exp ((2*x*t:ℝ)*Complex.I)*(arcCompact n t:ℂ)).im)=
    (∫t:ℝ,Complex.exp ((2*x*t:ℝ)*Complex.I)*(arcCompact n t:ℂ)).im:=integral_im (arcKernel_L1 n x)
  rw [←H]
  have E(t:ℝ):(Complex.exp ((2*x*t:ℝ)*Complex.I)*(arcCompact n t:ℂ)).im=
      arcCompact n t*sin (2*x*t):=by
    rw [Complex.exp_mul_I]
    simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  simp_rw [E]
  rw [←intervalIntegral.integral_eq_integral_of_support_subset (a:=(-1:ℝ)) (b:=1)]
  · rw [weighted_cos_change n (fun t=>sin (2*x*t))]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t T;unfold arcCompact;simp [T,mul_comm]
  · intro t T
    by_contra H
    have Q:t∉Ioo (-1:ℝ) 1:=fun X=>H (Ioo_subset_Ioc_self X)
    exact T (by simp [arcCompact,Q])

theorem arcFourier_eq(n:ℕ)(x:ℝ):arcFourier n x=
    𝓕 (fun t:ℝ=>(arcCompact n t:ℂ)) (-x/π):=by
  unfold arcFourier
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact ae_of_all _ (fun t=>by
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero] <;> ring)

theorem allJ_atTop_zero(n:ℕ):Tendsto (allJ n) atTop (𝓝 0):=by
  have H:=Real.zero_at_infty_fourier (fun t:ℝ=>(arcCompact n t:ℂ))
  have L:Tendsto (fun x:ℝ=> -x/π) atTop (cocompact ℝ):=by
    have D:=((tendsto_neg_atTop_atBot (G:=ℝ)).atBot_div_const pi_pos : Tendsto (fun x:ℝ=>-x/π) atTop atBot)
    exact D.mono_right atBot_le_cocompact
  have E:Tendsto (arcFourier n) atTop (𝓝 0):=by
    apply (H.comp L).congr
    intro x;exact (arcFourier_eq n x).symm
  unfold allJ evenWave
  by_cases P:n%2=0
  · simp only [P,if_true,←arcFourier_re]
    simpa using ((Complex.continuous_re.tendsto 0).comp E).const_mul (((-1:ℝ)^(n/2))/π)
  · simp only [P,if_false,←arcFourier_im]
    simpa using ((Complex.continuous_im.tendsto 0).comp E).const_mul (((-1:ℝ)^(n/2))/π)

#print axioms arcsine_interval
#print axioms allJ_atTop_zero
end AdS5CFT4.Perturbative.BES
