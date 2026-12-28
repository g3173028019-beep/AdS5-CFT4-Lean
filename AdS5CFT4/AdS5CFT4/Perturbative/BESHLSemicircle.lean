import AdS5CFT4.Perturbative.BESBesselRecurrence
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The already independently derived ordinary J₁(2x)/x
is the true Fourier transform of the compact semicircle
weight. Prove the actual cosine Jacobian and imaginary
odd cancellation with the continuous, compactly supported
original function; no assumed Bessel table. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
open scoped Interval FourierTransform Topology

def semicircleWeight(t:ℝ):ℝ:=sqrt (1-t^2)
def semicircle(t:ℝ):ℂ:=(semicircleWeight t:ℂ)

theorem semicircle_cont:Continuous semicircle:=by unfold semicircle semicircleWeight;fun_prop

theorem semicircle_zero {t:ℝ}(T:t ∉ Ioo (-1:ℝ) 1):semicircleWeight t=0:=by
  apply sqrt_eq_zero_of_nonpos
  have H:t≤ -1 ∨ 1≤t:=by
    by_cases P:(-1:ℝ)<t
    · exact Or.inr (le_of_not_gt (fun Q=>T ⟨P,Q⟩))
    · exact Or.inl (le_of_not_gt P)
  rcases H with H|H <;>nlinarith

theorem semicircle_support:Function.support semicircle ⊆ Ioo (-1:ℝ) 1:=by
  intro t T
  by_contra H
  exact T (by simp [semicircle,semicircle_zero H])

theorem semicircle_compact:HasCompactSupport semicircle:=by
  apply isCompact_Icc.of_isClosed_subset isClosed_closure
  exact closure_minimal (semicircle_support.trans Ioo_subset_Icc_self) isClosed_Icc

theorem semicircle_L1:Integrable semicircle:=semicircle_cont.integrable_of_hasCompactSupport semicircle_compact

def semiKernel(y t:ℝ):ℂ:=Complex.exp ((-2*π*t*y:ℝ)*Complex.I)*semicircle t

theorem kernel_support(y:ℝ):Function.support (semiKernel y) ⊆ Ioo (-1:ℝ) 1:=by
  intro t T
  by_contra H
  exact T (by simp [semiKernel,semicircle,semicircle_zero H])

theorem semiKernel_L1(y:ℝ):Integrable (semiKernel y):=by
  have C:Continuous (semiKernel y):=by unfold semiKernel semicircle semicircleWeight;fun_prop
  have H:HasCompactSupport (semiKernel y):=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal ((kernel_support y).trans Ioo_subset_Icc_self) isClosed_Icc)
  exact C.integrable_of_hasCompactSupport H

theorem cosine_jacobian(x:ℝ):
    (∫t in (-1:ℝ)..1,semicircleWeight t*cos (2*x*t))=rawJ 1 x:=by
  let f:ℝ→ℝ:=fun t=>semicircleWeight t*cos (2*x*t)
  have C:Continuous f:=by unfold f semicircleWeight;fun_prop
  have H:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π) (g:=f)
    (fun t _=>hasDerivAt_cos t) (by fun_prop) C
  rw [cos_zero,cos_pi,intervalIntegral.integral_symm (a:=(-1:ℝ)) (b:=1)] at H
  have E:(∫t in (0:ℝ)..π,f (cos t)*(-sin t))= -(rawJ 1 x):=by
    unfold rawJ
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t T
    have P:sin t≥0:=sin_nonneg_of_mem_Icc (by simpa [uIcc_of_le pi_pos.le] using T)
    have K:semicircleWeight (cos t)=sin t:=by
      unfold semicircleWeight
      rw [show 1-(cos t)^2=(sin t)^2 by nlinarith [sin_sq_add_cos_sq t],sqrt_sq_eq_abs,abs_of_nonneg P]
    dsimp only [f]
    rw [K]
    norm_num only [Nat.reduceMul]
    ring
  simp only [Function.comp_apply] at H
  rw [E] at H
  exact neg_injective H.symm

theorem semiKernel_re(y t:ℝ):(semiKernel y t).re=semicircleWeight t*cos (2*(π*y)*t):=by
  unfold semiKernel semicircle
  rw [Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  rw [show -2*π*t*y= -(2*(π*y)*t) by ring,cos_neg]
  ring

theorem semiKernel_im(y t:ℝ):(semiKernel y t).im= -(semicircleWeight t*sin (2*(π*y)*t)):=by
  unfold semiKernel semicircle
  rw [Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  rw [show -2*π*t*y= -(2*(π*y)*t) by ring,sin_neg]
  ring

theorem semi_re_integral(y:ℝ):
    (∫t:ℝ,(semiKernel y t).re)=rawJ 1 (π*y):=by
  simp_rw [semiKernel_re]
  rw [←intervalIntegral.integral_eq_integral_of_support_subset (a:=(-1:ℝ)) (b:=1)]
  · exact cosine_jacobian (π*y)
  · intro t T
    by_contra H
    have Q:t ∉ Ioo (-1:ℝ) 1:=fun X=>H (Ioo_subset_Ioc_self X)
    exact T (by simp [semicircle_zero Q])

theorem semi_im_integral(y:ℝ):
    (∫t:ℝ,(semiKernel y t).im)=0:=by
  let f:ℝ→ℝ:=fun t=>(semiKernel y t).im
  have O(t:ℝ):f (-t)= -f t:=by
    unfold f
    rw [semiKernel_im,semiKernel_im]
    unfold semicircleWeight
    rw [neg_sq,show 2*(π*y)*(-t)= -(2*(π*y)*t) by ring,sin_neg]
    ring
  have H:(∫t:ℝ,f (-t))=∫t:ℝ,f t:=integral_neg_eq_self f volume
  simp_rw [O] at H
  rw [integral_neg] at H
  linarith

theorem actual_semicircle_fourier(y:ℝ):
    𝓕 semicircle y=((π/2*j1Scaled (π*y):ℝ):ℂ):=by
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫t:ℝ,semiKernel y t)=_
  apply Complex.ext
  · have R:(∫t:ℝ,(semiKernel y t).re)=(∫t:ℝ,semiKernel y t).re:=integral_re (semiKernel_L1 y)
    rw [←R,semi_re_integral,Complex.ofReal_re]
    unfold j1Scaled
    field_simp [pi_ne_zero]
  · have R:(∫t:ℝ,(semiKernel y t).im)=(∫t:ℝ,semiKernel y t).im:=integral_im (semiKernel_L1 y)
    rw [←R,semi_im_integral,Complex.ofReal_im]

theorem semicircle_sq_integral:(∫t:ℝ,‖semicircle t‖^2)=4/3:=by
  have E:(∫t:ℝ,‖semicircle t‖^2)=∫t in (-1:ℝ)..1,‖semicircle t‖^2:=by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro t T
    by_contra H
    have Q:t ∉ Ioo (-1:ℝ) 1:=fun X=>H (Ioo_subset_Ioc_self X)
    exact T (by simp [semicircle,semicircle_zero Q])
  rw [E]
  have K: (∫t in (-1:ℝ)..1,‖semicircle t‖^2)=∫t in (-1:ℝ)..1,1-t^2:=by
    apply intervalIntegral.integral_congr
    intro t T
    have P:t∈Icc (-1:ℝ) 1:=by simpa [uIcc_of_le (by norm_num :(-1:ℝ)≤1)] using T
    have Q:0 ≤ 1-t^2:=by nlinarith [mul_nonneg (show 0 ≤ t+1 by linarith [P.1]) (show 0 ≤ 1-t by linarith [P.2])]
    dsimp only [semicircle,semicircleWeight]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt Q]
  have C:Continuous (fun t:ℝ=>t^2):=by fun_prop
  rw [K,intervalIntegral.integral_sub (intervalIntegrable_const (c:=(1:ℝ))) (C.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const,integral_pow]
  norm_num

#print axioms actual_semicircle_fourier
#print axioms semicircle_sq_integral
end AdS5CFT4.Perturbative.BES
