import AdS5CFT4.Localization.AnnularCubicEdge
import AdS5CFT4.Localization.AnnularTracelessMoments
/-! # First actual nonradial SU(N) annular correction
For two coincident cubic monomial traces, use the independently measured
U(N) crossing, exact Gaussian common-center convolution and radial
quadratic mean/variance. The N^(-2) correction is an exact finite-N
consequence of the real Hermitian ensemble. -/
open Real Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnularCenter
open Annular

@[simp] theorem normal_moment_three:moment 3=0:=by
  have H:=tiltedMoment_recurrence 1 0
  simpa [moment,tiltedMoment] using H
@[simp] theorem normal_moment_four:moment 4=3:=by
  have H:=tiltedMoment_recurrence 2 0
  have E:tiltedMoment 2 0=1:=by simpa [moment,tiltedMoment] using moment_two
  rw [E] at H
  simpa [moment,tiltedMoment] using H
@[simp] theorem normal_moment_five:moment 5=0:=by
  have H:=tiltedMoment_recurrence 3 0
  have E:tiltedMoment 3 0=0:=by simpa [moment,tiltedMoment] using normal_moment_three
  rw [E] at H
  simpa [moment,tiltedMoment] using H
@[simp] theorem normal_moment_six:moment 6=15:=by
  have H:=tiltedMoment_recurrence 4 0
  have E:tiltedMoment 4 0=3:=by simpa [moment,tiltedMoment] using normal_moment_four
  rw [E] at H
  norm_num [moment,tiltedMoment] at H ⊢
  exact H

@[simp] theorem SU_constant_mean(n:ℕ):meanSU n 0=(n+2:ℝ):=by
  rw [actual_SU_mean]
  simp only [tracePower,pow_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [show (∫_ :cartan (n+2),((n+2:ℕ):ℝ) ∂weylMeasure (n+2))=
    ((n+2:ℕ):ℝ)*(∫_ :cartan (n+2),(1:ℝ) ∂weylMeasure (n+2)) by simp <;> ring]
  rw [MassLinear.measure_one]
  field_simp [(partition_pos (n+2)).ne']
  push_cast;ring

theorem SU_cov_symm(n p q:ℕ):covarianceSU n p q=covarianceSU n q p:=by
  unfold covarianceSU productSU
  rw [mul_comm (S (n+2) p) (S (n+2) q),mul_comm (meanSU n p) (meanSU n q)]

@[simp] theorem SU_cov_const(n p:ℕ):covarianceSU n p 0=0:=by
  rw [covarianceSU,SU_constant_mean,actual_SU_product,actual_SU_mean]
  simp only [tracePower,pow_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  simp_rw [mul_comm _ ((n+2:ℕ):ℝ),integral_const_mul]
  push_cast;ring
@[simp] theorem SU_cov_const_left(n p:ℕ):covarianceSU n 0 p=0:=by rw [SU_cov_symm,SU_cov_const]
@[simp] theorem SU_cov_linear_left(n p:ℕ):covarianceSU n 1 p=0:=by rw [SU_cov_symm,SU_linear_cov_zero]

theorem trace_two_radial(N:ℕ)(x:cartan N):tracePower N 2 x=MassRadius.R x/N:=by
  unfold tracePower JointHermite.scale MassRadius.R
  simp_rw [mul_pow,inv_pow,sq_sqrt (Nat.cast_nonneg _),←mul_sum]
  ring

theorem U_mean_two(n:ℕ):mean n 2=(n+2:ℝ):=by
  unfold mean
  simp_rw [trace_two_radial,integral_div]
  have R:=MassRadius.radial_integral (n+2) 1
  simp only [pow_one] at R
  rw [R]
  have H:(n+2:ℝ)≠0:=by positivity
  have P:partition (n+2)≠0:=(partition_pos _).ne'
  simp [MassRadius.step]
  push_cast;field_simp <;> ring

theorem U_cov_two(n:ℕ):connected n 2 2=2:=by
  unfold connected
  simp_rw [trace_two_radial,←sq,div_pow,integral_div,MassRadius.radial_integral]
  rw [U_mean_two]
  have H:(n+2:ℝ)≠0:=by positivity
  have P:partition (n+2)≠0:=(partition_pos _).ne'
  simp [MassRadius.step]
  push_cast;field_simp <;> ring

theorem SU_mean_two(n:ℕ):meanSU n 2=(n+2:ℝ)-1/(n+2:ℝ):=by
  have H:=mean_expand n 2
  rw [U_mean_two] at H
  norm_num [Finset.sum_range_succ,coefficient] at H
  push_cast at H
  have E:(n+2:ℝ)≠0:=by positivity
  field_simp [E] at H ⊢
  linarith

theorem SU_cov_two(n:ℕ):covarianceSU n 2 2=2-2/(n+2:ℝ)^2:=by
  have H:=covariance_expand n 2 2
  rw [U_cov_two] at H
  norm_num [Finset.sum_range_succ,coefficient,SU_linear_cov_zero] at H
  push_cast at H
  have E:(n+2:ℝ)≠0:=by positivity
  field_simp [E] at H ⊢
  linarith

theorem SU_cubic_exact(n:ℕ):covarianceSU (n+1) 3 3=
    3-15/(n+3:ℝ)^2+12/(n+3:ℝ)^4:=by
  have H:=covariance_expand (n+1) 3 3
  rw [cubic_U_exact n] at H
  norm_num [Finset.sum_range_succ,coefficient,SU_linear_cov_zero,SU_mean_two,SU_cov_two] at H
  push_cast at H
  have P:(n+3:ℝ)≠0:=by positivity
  rw [show (n:ℝ)+1+2=n+3 by ring] at H
  field_simp [P] at H ⊢
  linear_combination -H

theorem cubic_first_genus:
    Tendsto (fun n:ℕ↦(n+3:ℝ)^2*(covarianceSU (n+1) 3 3-3)) atTop (𝓝 (-15)):=by
  have H:Tendsto (fun n:ℕ↦1/(n+3:ℝ)^2) atTop (𝓝 0):=by
    simpa [Function.comp_def,div_pow] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 3)).pow 2
  have T:=(H.const_mul (12:ℝ)).const_add (-15:ℝ)
  simp only [mul_zero,add_zero] at T
  apply T.congr
  intro n
  rw [SU_cubic_exact n]
  have P:(n+3:ℝ)≠0:=by positivity
  field_simp <;> ring

#print axioms SU_cubic_exact
#print axioms cubic_first_genus
end AdS5CFT4.Localization.AnnularCenter
