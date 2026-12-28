import AdS5CFT4.Localization.SphereWilsonGeometry
import AdS5CFT4.Localization.DiskPairAngular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Actual integrated free DGRT contraction of two nested spherical circles
The real reciprocal kernel integral is derived from the already evaluated
positive squared angular Green moment using a genuine periodic derivative
of sinθ/(a−b cosθ). Then the literal four-dimensional free-field
contraction is integrated over both actual circles: its value depends
only on the two complementary cap areas. No zero-instanton identification
or interacting non-Abelian 2d YM theorem is used in this integration.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.SphereWilsonPeriod
open SphereWilsonGeometry
def den(a b u:ℝ):ℝ:=a-b*cos u
theorem den_pos {a b:ℝ}(P:0<a-b)(B0:0≤b)(u:ℝ):0<den a b u:=by
  unfold den
  nlinarith only [P,mul_nonneg B0 (sub_nonneg.mpr (cos_le_one u))]
def periodicPrimitive(a b u:ℝ):ℝ:=sin u/den a b u
def derivative(a b u:ℝ):ℝ:=(a*cos u-b)/(den a b u)^2
theorem primitive_D {a b:ℝ}(P:0<a-b)(B0:0≤b)(u:ℝ):
    HasDerivAt (periodicPrimitive a b) (derivative a b u) u:=by
  have D:=den_pos P B0 u
  have K:=((Real.hasDerivAt_cos u).const_mul b).const_sub a
  apply ((Real.hasDerivAt_sin u).div K D.ne').congr_deriv
  unfold derivative den
  have E:cos u*(a-b*cos u)-sin u*(-(b*(-sin u)))=a*cos u-b:=by
    linear_combination -b*(sin_sq_add_cos_sq u)
  rw [E]
theorem derivative_cont {a b:ℝ}(P:0<a-b)(B0:0≤b):Continuous (derivative a b):=by
  unfold derivative
  exact ((continuous_cos.const_mul a).sub continuous_const).div
    ((continuous_const.sub (continuous_cos.const_mul b)).pow 2)
    (fun u ↦pow_ne_zero 2 (den_pos P B0 u).ne')
theorem derivative_zero {a b:ℝ}(P:0<a-b)(B0:0≤b):
    (∫u in -π..π,derivative a b u)=0:=by
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [pi_pos] : -π≤π)
    (fun u _ ↦(primitive_D P B0 u).continuousAt.continuousWithinAt)
    (fun u _ ↦primitive_D P B0 u) ((derivative_cont P B0).intervalIntegrable _ _)
  simpa [periodicPrimitive] using H
theorem reciprocal {a b:ℝ}(P:0<a-b)(B0:0≤b):
    (∫u in -π..π,1/(den a b u))=2*π/sqrt (a^2-b^2):=by
  have A0:0<a:=by linarith
  have Q:0<a+b:=by linarith
  have H:0<a^2-b^2:=by nlinarith only [mul_pos P Q]
  have D:Continuous (den a b):=continuous_const.sub (continuous_cos.const_mul b)
  have F:Continuous (fun u ↦1/(den a b u)):=continuous_const.div D (fun u ↦(den_pos P B0 u).ne')
  have G:Continuous (fun u ↦1/(den a b u)^2):=continuous_const.div (D.pow 2) (fun u ↦pow_ne_zero 2 (den_pos P B0 u).ne')
  have N:π≥ -π:=by linarith [pi_pos]
  have I:IntervalIntegrable (fun u ↦(a^2-b^2)*(1/(den a b u)^2)) volume (-π) π:=
    (G.intervalIntegrable _ _).const_mul _
  have J:IntervalIntegrable (fun u ↦b*derivative a b u) volume (-π) π:=
    ((derivative_cont P B0).intervalIntegrable _ _).const_mul _
  have E:(∫u in -π..π,a*(1/(den a b u)))=
    ∫u in -π..π,(a^2-b^2)*(1/(den a b u)^2)-b*derivative a b u:=by
    apply intervalIntegral.integral_congr
    intro u _
    have W:=den_pos P B0 u
    unfold derivative
    field_simp [W.ne']
    unfold den
    ring
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub I J,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      derivative_zero P B0,mul_zero,sub_zero] at E
  have K:(∫u in -π..π,1/(den a b u)^2)=2*π*a/((a^2-b^2)*sqrt (a^2-b^2)):=by
    rw [intervalIntegral.integral_of_le N,integral_Ioc_eq_integral_Ioo]
    simp only [den,one_div]
    exact DiskPairAngular.angular_explicit P Q
  rw [K] at E
  apply (mul_left_cancel₀ A0.ne')
  rw [E]
  field_simp [H.ne',(sqrt_pos.2 H).ne'] <;>ring
theorem reduced_form {a b:ℝ}(A0:a∈Ioo (0:ℝ) π)(B0:b∈Ioo (0:ℝ) π)(H:cos a≠cos b)(u:ℝ):
    reduced a b u=(A a b-((A a b)^2-(B a b)^2)/(den (A a b) (B a b) u))/2:=by
  have P:=cos_gap A0 B0 H u
  unfold reduced den
  field_simp [P.ne']
  linear_combination (B a b)^2*(sin_sq_add_cos_sq u)
theorem reduced_integral {a b:ℝ}(A0:a∈Ioo (0:ℝ) π)(B0:b∈Ioo (0:ℝ) π)(H:cos a≠cos b):
    (∫u in -π..π,reduced a b u)=π*(A a b-abs (cos a-cos b)):=by
  have BB:0≤B a b:=(mul_pos (sin_pos_of_pos_of_lt_pi A0.1 A0.2) (sin_pos_of_pos_of_lt_pi B0.1 B0.2)).le
  have D0:=gap0 (a:=a) (b:=b) H
  have F:Continuous (fun u ↦1/den (A a b) (B a b) u):=
    continuous_const.div (continuous_const.sub (continuous_cos.const_mul (B a b))) (fun u ↦(den_pos D0 BB u).ne')
  have C:IntervalIntegrable (fun u:ℝ ↦A a b) volume (-π) π:=intervalIntegrable_const
  have J:IntervalIntegrable (fun u ↦((A a b)^2-(B a b)^2)*(1/den (A a b) (B a b) u)) volume (-π) π:=
    (F.intervalIntegrable _ _).const_mul _
  have E:(∫u in -π..π,reduced a b u)=
    (∫u in -π..π,A a b-((A a b)^2-(B a b)^2)*(1/den (A a b) (B a b) u))/2:=by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u _
    rw [reduced_form A0 B0 H]
    ring
  rw [E,intervalIntegral.integral_sub C J,intervalIntegral.integral_const_mul,reciprocal D0 BB,
    intervalIntegral.integral_const,smul_eq_mul,discriminant,sqrt_sq_eq_abs]
  have Z:abs (cos a-cos b)≠0:=abs_ne_zero.mpr (sub_ne_zero.mpr H)
  field_simp [Z]
  rw [←sq_abs (cos a-cos b)]
  ring
theorem period(a b:ℝ):Function.Periodic (reduced a b) (2*π):=by
  intro u;unfold reduced;simp only [cos_add_two_pi,sin_add_two_pi]
theorem actual_inner {a b:ℝ}(A0:a∈Ioo (0:ℝ) π)(B0:b∈Ioo (0:ℝ) π)(H:cos a≠cos b)(s:ℝ):
    (∫t in (0:ℝ)..2*π,kernel a b t s)=π*(A a b-abs (cos a-cos b)):=by
  simp_rw [kernel_actual A0 B0 H]
  rw [intervalIntegral.integral_comp_sub_right]
  have L:0-s+2*π=2*π-s:=by ring
  rw [←L,(period a b).intervalIntegral_add_eq (0-s) (-π)]
  rw [show -π+2*π=π by ring,reduced_integral A0 B0 H]
def crossKernel(a b:ℝ):ℝ:=∫s in (0:ℝ)..2*π,∫t in (0:ℝ)..2*π,kernel a b t s
def north(a:ℝ):ℝ:=2*π*(1-cos a)
def south(a:ℝ):ℝ:=2*π*(1+cos a)
theorem actual_area {a b:ℝ}(A0:a∈Ioo (0:ℝ) π)(B0:b∈Ioo (0:ℝ) π)(H:cos b<cos a):
    crossKernel a b=north a*south b/2:=by
  unfold crossKernel
  simp_rw [actual_inner A0 B0 H.ne.symm]
  rw [abs_of_pos (sub_pos.mpr H),intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  unfold A north south
  ring
#print axioms primitive_D
#print axioms reciprocal
#print axioms actual_area
end AdS5CFT4.Localization.SphereWilsonPeriod
