import AdS5CFT4.Perturbative.BESDHMComplexHeatAnalytic

/-! Actual annular continuation domain of the measured Gamma kernel
when the first integration variable is moved radially and the
second remains on its unit circle. This verifies the actual argument and the safe annulus bound;
the final pointwise composition wrapper is omitted after timeout. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter
open scoped Topology

def complexCircleArg(g:ℝ)(w:ℂ)(φ:ℝ):ℂ:=
    (g:ℂ)*(w+w⁻¹-circular 1 φ-(circular 1 φ)⁻¹)

theorem circular_sum_real(θ:ℝ):
    circular 1 θ+(circular 1 θ)⁻¹=(2*Real.cos θ:ℝ):=by
  rw [←circular_inv_reflect,circular_reflection]
  simp [weight]

theorem actual_circle_arg_real(g θ φ:ℝ):
    complexCircleArg g (circular 1 θ) φ=(argument g (θ,φ):ℂ):=by
  unfold complexCircleArg argument
  rw [show circular 1 θ+(circular 1 θ)⁻¹-circular 1 φ-(circular 1 φ)⁻¹=
    (circular 1 θ+(circular 1 θ)⁻¹)-(circular 1 φ+(circular 1 φ)⁻¹) by ring,
    circular_sum_real,circular_sum_real]
  push_cast
  ring

theorem circle_inverse_im(θ:ℝ):
    ((circular 1 θ)⁻¹).im= -(circular 1 θ).im:=by
  rw [Complex.inv_im,Complex.normSq_eq_norm_sq,circular_norm]
  norm_num

theorem radial_arg_im(g θ φ r:ℝ):
    (complexCircleArg g (radialPoint r θ) φ).im=
      g*(r-r⁻¹)*(circular 1 θ).im:=by
  unfold complexCircleArg radialPoint
  rw [mul_inv_rev]
  simp only [Complex.mul_im,Complex.sub_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,zero_add,add_zero,←Complex.ofReal_inv,circle_inverse_im]
  ring

theorem actual_radial_safe_strip(g θ φ r:ℝ)(H:|g| *|r-r⁻¹|<1):
    complexCircleArg g (radialPoint r θ) φ∈gammaSafeStrip:=by
  change |(complexCircleArg g (radialPoint r θ) φ).im|<1
  rw [radial_arg_im,abs_mul,abs_mul]
  have U:=Complex.abs_im_le_norm (circular 1 θ)
  rw [circular_norm] at U
  calc _≤|g| *|r-r⁻¹| *1:=mul_le_mul_of_nonneg_left U (by positivity)
       _<1:=by simpa

def continuedCircleKernel(g ℓ:ℝ)(w:ℂ)(φ:ℝ):ℂ:=
    complexGammaPhase ℓ (complexCircleArg g w φ)

theorem actual_continued_kernel_boundary(g ℓ θ φ:ℝ):
    continuedCircleKernel g ℓ (circular 1 θ) φ=(gammaKernel g ℓ (θ,φ):ℂ):=by
  rw [continuedCircleKernel,actual_circle_arg_real,actual_gamma_real_slice,gammaKernel]

theorem complexCircleArg_diff(g:ℝ)(w:ℂ)(φ:ℝ)(N:w≠0):
    DifferentiableAt ℂ (fun z=>complexCircleArg g z φ) w:=by
  unfold complexCircleArg
  exact ((((differentiableAt_id.add (differentiableAt_id.inv N)).sub_const _).sub_const _)).const_mul _

#print axioms actual_continued_kernel_boundary
#print axioms actual_radial_safe_strip
#print axioms complexCircleArg_diff
end AdS5CFT4.Perturbative.BES
