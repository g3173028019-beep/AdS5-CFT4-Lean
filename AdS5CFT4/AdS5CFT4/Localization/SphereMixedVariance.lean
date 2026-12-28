import AdS5CFT4.Localization.SphereLocalFlux
/-! # True self-circle Wilson variance and its mixed local source
The gauge-plus-scalar kernel on one latitude is constant away
from coincident parameters. Integrating it over the actual
finite circle measure removes the measure-zero diagonal and yields
the exact free Wilson variance. In the anti-Hermitian paper
convention, converting to the two-matrix Hermitian variables gives
component variance 2 g² A₁ A₂/A² and imaginary mixed coefficient
i times 2 g² (opposite area)/A². This uses the actual circle
kernel and the independent separated mixed period, not a supplied
matrix covariance guessed from the expected area law.
-/
open Real Set MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.Localization.SphereMixedVariance
open SphereWilsonGeometry SphereWilsonPeriod SphereLocalPeriod

theorem same_sep(a t s:ℝ):distSq a a t s=2*(sin a)^2*(1-cos (t-s)):=by
  rw [actual_sep]
  unfold A B
  linear_combination -2*(sin_sq_add_cos_sq a)

theorem same_kernel {a t s:ℝ}(P:a∈Ioo (0:ℝ) π)(H:cos (t-s)≠1):
    kernel a a t s=(sin a)^2/2:=by
  unfold kernel
  rw [scalar_inner,tangent_inner,same_sep]
  have S:0<sin a:=sin_pos_of_pos_of_lt_pi P.1 P.2
  have D:1-cos (t-s)≠0:=sub_ne_zero.mpr H.symm
  unfold B
  field_simp [S.ne',D]
  linear_combination cos (t-s)*(sin_sq_add_cos_sq a)

theorem same_inner {a s:ℝ}(P:a∈Ioo (0:ℝ) π)(S:s∈Ioo (0:ℝ) (2*π)):
    (∫t in (0:ℝ)..2*π,kernel a a t s)=π*(sin a)^2:=by
  have E:(∫t in (0:ℝ)..2*π,kernel a a t s)=∫t in (0:ℝ)..2*π,(sin a)^2/2:=by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne s] with t T H
    rw [uIoc_of_le (by positivity : (0:ℝ)≤2*π)] at H
    have L:-(2*π)<t-s:=by linarith [H.1,S.2]
    have U:t-s<2*π:=by linarith [H.2,S.1]
    have C:cos (t-s)≠1:=by
      intro J
      have Z: t-s=0:=(cos_eq_one_iff_of_lt_of_lt L U).1 J
      exact T (sub_eq_zero.mp Z)
    exact same_kernel P C
  rw [E,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem same_double {a:ℝ}(P:a∈Ioo (0:ℝ) π):
    (∫s in (0:ℝ)..2*π,∫t in (0:ℝ)..2*π,kernel a a t s)=2*π^2*(sin a)^2:=by
  have E:(∫s in (0:ℝ)..2*π,∫t in (0:ℝ)..2*π,kernel a a t s)=
      ∫s in (0:ℝ)..2*π,π*(sin a)^2:=by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (2*π)] with s S0 H
    rw [uIoc_of_le (by positivity : (0:ℝ)≤2*π)] at H
    exact same_inner P ⟨H.1,lt_of_le_of_ne H.2 S0⟩
  rw [E,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

def variance(g a:ℝ):ℝ:=g/(4*π^2)*(∫s in (0:ℝ)..2*π,∫t in (0:ℝ)..2*π,kernel a a t s)
def mixedAmp(g a b s:ℝ):ℝ:=g/(4*π^2)*(∫t in (0:ℝ)..2*π,mixedKernel a b t s)

theorem variance_actual {a:ℝ}(P:a∈Ioo (0:ℝ) π)(g:ℝ):
    variance g a=g*(sin a)^2/2:=by
  rw [variance,same_double P]
  field_simp [pi_ne_zero] <;>ring

theorem variance_matrix {a:ℝ}(P:a∈Ioo (0:ℝ) π)(g:ℝ):
    variance g a=2*g*north a*south a/(4*π)^2:=by
  rw [variance_actual P]
  unfold north south
  field_simp [pi_ne_zero]
  linear_combination 16*g*(sin_sq_add_cos_sq a)

theorem mixedAmp_inside {a b:ℝ}(P:a∈Icc (0:ℝ) π)(Q:b∈Icc (0:ℝ) π)(H:cos a<cos b)(g s:ℝ):
    mixedAmp g a b s=2*g*south a/(4*π)^2:=by
  rw [mixedAmp,inside P Q H]
  field_simp [pi_ne_zero] <;>ring

theorem mixedAmp_outside {a b:ℝ}(P:a∈Icc (0:ℝ) π)(Q:b∈Icc (0:ℝ) π)(H:cos b<cos a)(g s:ℝ):
    mixedAmp g a b s= -2*g*north a/(4*π)^2:=by
  rw [mixedAmp,outside P Q H]
  field_simp [pi_ne_zero] <;>ring

#print axioms same_double
#print axioms variance_matrix
#print axioms mixedAmp_inside
#print axioms mixedAmp_outside
end AdS5CFT4.Localization.SphereMixedVariance
