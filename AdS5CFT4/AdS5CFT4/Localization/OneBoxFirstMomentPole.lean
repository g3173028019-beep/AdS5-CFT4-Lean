import AdS5CFT4.Localization.OneBoxIntegral
/-! The cubic chiral source moves the one-box residue by a first moment of
the real rational kernel. This first moment is a symmetric improper
integral, NOT the unrestricted Lebesgue integral of x K(x). The vanishing
sum of imaginary residues is deduced from the original product tail. -/
noncomputable section
open MeasureTheory Finset Filter Complex
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

private theorem inv_limit : Tendsto (fun x:ℝ↦x⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero

private theorem shifted_limit(b:ℝ):
    Tendsto (fun x:ℝ↦1-b*x⁻¹) atTop (𝓝 1):=by
  simpa using tendsto_const_nhds.sub (inv_limit.const_mul b)

private theorem denom_limit(b:ℝ):
    Tendsto (fun x:ℝ↦x⁻¹^2+(1-b*x⁻¹)^2) atTop (𝓝 1):=by
  simpa using (inv_limit.pow 2).add ((shifted_limit b).pow 2)

theorem scaled_lorentz(b:ℝ):
    Tendsto (fun x:ℝ↦x*(1+(x-b)^2)⁻¹) atTop (𝓝 0):=by
  have H: Tendsto (fun x:ℝ↦x⁻¹/(x⁻¹^2+(1-b*x⁻¹)^2)) atTop (𝓝 0):=by
    convert inv_limit.div (denom_limit b) one_ne_zero using 1
    norm_num
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have D:0<x⁻¹^2+(1-b*x⁻¹)^2:=by positivity
  field_simp [ne_of_gt hx,ne_of_gt D]
  <;> ring

theorem scaled_odd(b:ℝ):
    Tendsto (fun x:ℝ↦x*oddPole b x) atTop (𝓝 1):=by
  have H: Tendsto (fun x:ℝ↦(1-b*x⁻¹)/(x⁻¹^2+(1-b*x⁻¹)^2)) atTop (𝓝 1):=by
    convert (shifted_limit b).div (denom_limit b) one_ne_zero using 1
    norm_num
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have D:0<x⁻¹^2+(1-b*x⁻¹)^2:=by positivity
  unfold oddPole
  field_simp [ne_of_gt hx,ne_of_gt D]
  <;> ring

theorem scaled_kernel{N:ℕ}(a:Fin N→ℝ):
    Tendsto (fun x:ℝ↦x*positiveKernel a x) atTop (𝓝 0):=by
  have T:=tendsto_finsetSum (univ:Finset (Fin N)) (fun i _↦scaled_lorentz (a i))
  simp at T
  apply squeeze_zero' _ _ T
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact mul_nonneg hx (kernel_nonneg a x)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (kernel_bound a x) hx

theorem imaginary_sum_zero{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a):
    ∑i:Fin N,(colourTerm a i).im=0:=by
  have H:Tendsto (fun x:ℝ↦x*positiveKernel a x) atTop
      (𝓝 (-(∑i:Fin N,(colourTerm a i).im))):=by
    have S:=tendsto_finsetSum (univ:Finset (Fin N)) (fun i _↦
      ((scaled_lorentz (a i)).const_mul (colourTerm a i).re).sub
      ((scaled_odd (a i)).const_mul (colourTerm a i).im))
    simp only [mul_zero,mul_one,zero_sub,sum_neg_distrib] at S
    apply S.congr'
    filter_upwards with x
    rw [real_partialFractions a A,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  exact neg_eq_zero.mp (tendsto_nhds_unique H (scaled_kernel a))

def markedTerm{N:ℕ}(a:Fin N→ℝ)(i:Fin N):ℂ:=((a i:ℂ)-Complex.I)*colourTerm a i

theorem marked_pole(b x:ℝ)(c:ℂ):
    x*(c.re*(1+(x-b)^2)⁻¹-c.im*oddPole b x)=
    (((b:ℂ)-Complex.I)*c).re*(1+(x-b)^2)⁻¹ -
    (((b:ℂ)-Complex.I)*c).im*oddPole b x - c.im:=by
  unfold oddPole
  simp [Complex.mul_re,Complex.mul_im]
  field_simp
  <;> ring

theorem marked_partialFractions{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(x:ℝ):
    x*positiveKernel a x=∑i:Fin N,((markedTerm a i).re*(1+(x-a i)^2)⁻¹ -
      (markedTerm a i).im*oddPole (a i) x):=by
  rw [real_partialFractions a A,mul_sum]
  simp_rw [marked_pole]
  rw [sum_sub_distrib,imaginary_sum_zero a A,sub_zero]
  rfl

theorem first_moment_cutoff{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a):
    Tendsto (fun R:ℝ↦∫x:ℝ in -R..R,x*positiveKernel a x) atTop
      (𝓝 (Real.pi*∑i:Fin N,(markedTerm a i).re)):=by
  have S:=tendsto_finsetSum (univ:Finset (Fin N)) (fun i _↦term_cutoff (a i) (markedTerm a i))
  rw [←sum_mul,mul_comm] at S
  apply S.congr'
  filter_upwards with R
  simp_rw [marked_partialFractions a A]
  rw [intervalIntegral.integral_finsetSum]
  intro i _
  exact ((lorentz_integrable (a i)).intervalIntegrable.const_mul _).sub
    (((odd_continuous (a i)).intervalIntegrable _ _).const_mul _)

#print axioms imaginary_sum_zero
#print axioms first_moment_cutoff
end AdS5CFT4.Localization.OneBox
