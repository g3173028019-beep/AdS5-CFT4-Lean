import AdS5CFT4.Perturbative.TorusFourierHilbert

/-! The actual world-sheet Green series is summed in the Hilbert
space, where scalar coefficient squares really are summable.
The spectral PDE against every individual Fourier mode and
the true zero-average condition follow without any pointwise
absolute convergence claim for the unsquared Green coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex Real MeasureTheory Set Filter EisensteinSeries
open scoped UpperHalfPlane InnerProductSpace

def latticeNorm(z:ℍ)(k:Labels):ℝ:=‖(k 0:ℂ)*(z:ℂ)+k 1‖
def greenCoeff(z:ℍ)(k:Labels):ℂ:=(z.im/(Real.pi*latticeNorm z k^2):ℝ)

theorem lattice_sq(z:ℍ)(k:Labels):
    latticeNorm z k^2=momentumSq z.re z.im (k 1) (k 0):=by
  unfold latticeNorm momentumSq
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem coefficient_square(z:ℍ)(k:Labels):
    ‖greenCoeff z k‖^2=(z.im/Real.pi)^2*‖eisSummand 4 k z‖:=by
  unfold greenCoeff latticeNorm eisSummand
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_zpow]
  norm_num [_root_.zpow_neg]
  rw [div_pow,mul_pow,div_eq_mul_inv,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,←pow_mul]
  ring

theorem green_coefficient_summable(z:ℍ):Summable (fun k=>‖greenCoeff z k‖^2):=by
  simp_rw [coefficient_square]
  exact (summable_norm_eisSummand (k:=4) (by decide) z).mul_left _

theorem green_summable(z:ℍ):Summable (fun k=>greenCoeff z k • waveLp k):=by
  have H:=(wave_orthonormal.orthogonalFamily.summable_iff_norm_sq_summable (greenCoeff z)).2
    (green_coefficient_summable z)
  simpa only [LinearIsometry.toSpanSingleton_apply] using H

def green(z:ℍ):Lp ℂ 2 cell:=∑'k,greenCoeff z k • waveLp k

theorem green_fourier(z:ℍ)(k:Labels):inner ℂ (waveLp k) (green z)=greenCoeff z k:=by
  have H:=(green_summable z).hasSum.mapL (innerSL ℂ (waveLp k))
  change HasSum (fun j=>inner ℂ (waveLp k) (greenCoeff z j • waveLp j))
    (inner ℂ (waveLp k) (green z)) at H
  have E(j:Labels):inner ℂ (waveLp k) (greenCoeff z j • waveLp j)=
      if j=k then greenCoeff z k else 0:=by
    rw [inner_smul_right,wave_inner]
    by_cases h:j=k
    · subst j;simp
    · have hj:k≠j:=Ne.symm h
      simp [h,hj]
  simp_rw [E] at H
  exact H.unique (hasSum_ite_eq k (greenCoeff z k))

theorem green_zero_coeff(z:ℍ):greenCoeff z 0=0:=by
  unfold greenCoeff latticeNorm
  simp

theorem green_mean(z:ℍ):(∫p, green z p ∂cell)=0:=by
  have H:=green_fourier z 0
  rw [green_zero_coeff,MeasureTheory.L2.inner_def] at H
  have E:(fun p=>inner ℂ (waveLp 0 p) (green z p))=ᵐ[cell] (fun p=>green z p):=by
    filter_upwards [MemLp.coeFn_toLp (wave_memLp 0 2)] with p hp
    change (waveLp 0:ℝ×ℝ→ℂ) p=wave 0 p at hp
    rw [hp,RCLike.inner_apply']
    simp [wave,mode,character,coeff]
  rw [integral_congr_ae E] at H
  exact H

theorem laplace_scale(x y:ℝ)(c:ℂ)(f:ℝ→ℝ→ℂ)(u v:ℝ):
    Laplacian x y (fun s t=>c*f s t) u v=c*Laplacian x y f u v:=by
  unfold Laplacian
  simp_rw [deriv_const_mul_field]
  ring

theorem green_modal_inverse(z:ℍ)(k:Labels)(hk:k≠0)(u v:ℝ):
    ((z.im/4:ℝ):ℂ)*Laplacian z.re z.im
      (fun s t=>greenCoeff z k*mode (k 1) (k 0) s t) u v=
        -(Real.pi:ℂ)*mode (k 1) (k 0) u v:=by
  have X:(k 1,k 0)≠(0,0):=by
    intro E
    apply hk
    have H:=Prod.mk.inj E
    funext i
    fin_cases i <;> simp [H.1,H.2]
  have P:0<momentumSq z.re z.im (k 1) (k 0):=momentum_pos _ _ z.im_pos _ _ X
  rw [laplace_scale,mode_laplace _ _ z.im_pos]
  unfold greenCoeff
  rw [lattice_sq]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr z.im_ne_zero,Complex.ofReal_ne_zero.mpr P.ne',
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
#print axioms green_summable
#print axioms green_fourier
#print axioms green_mean
#print axioms green_modal_inverse
end AdS5CFT4.Perturbative.Torus
