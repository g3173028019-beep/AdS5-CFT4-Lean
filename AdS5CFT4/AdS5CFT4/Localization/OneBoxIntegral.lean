import AdS5CFT4.Localization.OneBoxRealPartial
/-! The exact real one-instanton color Hessian is the genuine integral of
a nonnegative, uniformly integrable product complement. This proves
removability of the apparent collision poles in the measured summation.
No assumption about the all-box sector is made. -/
noncomputable section
open MeasureTheory Finset Filter Complex
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

theorem term_cutoff(b:ℝ)(c:ℂ):
    Tendsto (fun R:ℝ↦ ∫x:ℝ in -R..R,
      c.re*(1+(x-b)^2)⁻¹ - c.im*oddPole b x) atTop (𝓝 (c.re*Real.pi)):=by
  have L:=lorentz_cutoff_pi b
  have O:=odd_cutoff_zero b
  have T: Tendsto (fun R:ℝ↦c.re*(∫x:ℝ in -R..R,(1+(x-b)^2)⁻¹)-
      c.im*(∫x:ℝ in -R..R,oddPole b x)) atTop (𝓝 (c.re*Real.pi)):=by
    simpa using (L.const_mul c.re).sub (O.const_mul c.im)
  apply T.congr'
  filter_upwards with R
  rw [intervalIntegral.integral_sub ((lorentz_integrable b).intervalIntegrable.const_mul _)
      (((odd_continuous b).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem finite_colour_integral{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a):
    (∫x:ℝ,positiveKernel a x)=Real.pi*(colour a 0).re:=by
  have L:=intervalIntegral_tendsto_integral (kernel_integrable a) tendsto_neg_atTop_atBot tendsto_id
  have S:=tendsto_finsetSum (univ:Finset (Fin N)) (fun i _↦term_cutoff (a i) (colourTerm a i))
  have E:Tendsto (fun R:ℝ↦∫x:ℝ in -R..R,positiveKernel a x) atTop
      (𝓝 (∑i:Fin N,(colourTerm a i).re*Real.pi)):=by
    apply S.congr'
    filter_upwards with R
    simp_rw [real_partialFractions a A]
    rw [intervalIntegral.integral_finsetSum]
    intro i _
    exact ((lorentz_integrable (a i)).intervalIntegrable.const_mul _).sub
      (((odd_continuous (a i)).intervalIntegrable _ _).const_mul _)
  rw [tendsto_nhds_unique L E,mul_comm,colour,Complex.re_sum,sum_mul]
  rfl

def regularHessian{N:ℕ}(a:Fin N→ℝ):ℝ:=-(2/Real.pi)*(∫x:ℝ,positiveKernel a x)

theorem true_hessian_integral{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a):
    deriv (deriv (fun m:ℝ↦(EllipsoidInstantonSectors.coefficient a 1 1 (shifted m) 1).re)) 0=
      regularHessian a:=by
  rw [mass_hessian a A,regularHessian,finite_colour_integral a A,rawHessian]
  field_simp [Real.pi_ne_zero]

theorem global_regular_bound{N:ℕ}(a:Fin N→ℝ):
    -2*(N:ℝ)≤regularHessian a ∧ regularHessian a≤0:=by
  have H:=kernel_mass_bound a
  unfold regularHessian
  constructor
  · rw [show -(2/Real.pi)*(∫x:ℝ,positiveKernel a x)=(-2*(∫x:ℝ,positiveKernel a x))/Real.pi by ring]
    apply (le_div_iff₀ Real.pi_pos).mpr
    nlinarith [H.2]
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0≤2/Real.pi)) H.1

#print axioms finite_colour_integral
#print axioms true_hessian_integral
#print axioms global_regular_bound
end AdS5CFT4.Localization.OneBox
