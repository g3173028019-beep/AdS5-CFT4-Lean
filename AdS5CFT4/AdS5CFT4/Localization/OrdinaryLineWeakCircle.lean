import Mathlib
/-! Beccaria--Giombi--Tseytlin arXiv:1712.06874 Eq.(1.1),
(1.6), (2.53). Original generic scalar coupling ζ on the
ordinary unit circular Wilson loop. Tree scalar/gauge
propagator and planar color coefficient λ/(8π²) are physical
inputs. The actual one-gluon finite-cutoff arc-period and
subtraction are independently integrated in position space. -/
noncomputable section
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryWeak

def ct(x:ℝ):ℝ:=cos x/sin x
def cscSq(x:ℝ):ℝ:=(sin x^2)⁻¹
theorem sin_nonzero{x:ℝ}(P:0<x)(Q:x<π):sin x≠0:=(sin_pos_of_pos_of_lt_pi P Q).ne'
theorem ct_deriv{x:ℝ}(H:sin x≠0):HasDerivAt ct (-cscSq x) x:=by
  have D:=(hasDerivAt_cos x).div (hasDerivAt_sin x) H
  unfold ct cscSq
  convert D using 1
  · field_simp [H]
    nlinarith [sin_sq_add_cos_sq x]

theorem ct_reflect(x:ℝ):ct (π-x)= -ct x:=by unfold ct;rw [cos_pi_sub,sin_pi_sub,neg_div]

def circleKernel(z y:ℝ):ℝ:= (z^2-cos (2*y))/(4*sin y^2)
def reduceKernel(z y:ℝ):ℝ:=1+(z^2-1)*cscSq y/2

theorem original_reduced(z:ℝ){y:ℝ}(H:sin y≠0):
    2*circleKernel z y=reduceKernel z y:=by
  unfold circleKernel reduceKernel cscSq
  rw [cos_two_mul']
  field_simp [H]
  nlinarith [sin_sq_add_cos_sq y]

theorem reduced_reflect(z y:ℝ):reduceKernel z (π-y)=reduceKernel z y:=by
  unfold reduceKernel cscSq
  rw [sin_pi_sub]

theorem csc_cont{a:ℝ}(A:0<a)(B:a<π/2):ContinuousOn cscSq (Icc a (π-a)):=by
  unfold cscSq
  exact (continuous_sin.continuousOn.pow 2).inv₀ (fun y Y=>pow_ne_zero _ (sin_nonzero
    (lt_of_lt_of_le A Y.1) (by linarith [Y.2])))

theorem reduced_cont(z:ℝ){a:ℝ}(A:0<a)(B:a<π/2):ContinuousOn (reduceKernel z) (Icc a (π-a)):=by
  unfold reduceKernel
  exact continuousOn_const.add ((continuousOn_const.mul (csc_cont A B)).div_const 2)

theorem reduced_integrable(z:ℝ){a:ℝ}(A:0<a)(B:a<π/2):
    IntervalIntegrable (reduceKernel z) volume a (π-a):=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith)]
  exact reduced_cont z A B

def orderedCut(z a:ℝ):ℝ:=∫y in a..π-a,(2*π-2*y)*(2*circleKernel z y)
def oneGluon(lam z a:ℝ):ℝ:=lam/(8*π^2)*orderedCut z a
def perimeter(lam z a:ℝ):ℝ:=lam/(8*π)*(z^2-1)*ct a

theorem ordered_to_period(z:ℝ){a:ℝ}(A:0<a)(B:a<π/2):
    orderedCut z a=π*∫y in a..π-a,reduceKernel z y:=by
  let f(y:ℝ):ℝ:=(2*π-2*y)*reduceKernel z y
  have I:IntervalIntegrable f volume a (π-a):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact (show Continuous (fun y:ℝ=>2*π-2*y) by fun_prop).continuousOn.mul (reduced_cont z A B)
  have J:IntervalIntegrable (fun y=>2*y*reduceKernel z y) volume a (π-a):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact (show Continuous (fun y:ℝ=>2*y) by fun_prop).continuousOn.mul (reduced_cont z A B)
  have E:orderedCut z a=∫y in a..π-a,f y:=by
    unfold orderedCut f
    apply integral_congr
    intro y Y
    rw [uIcc_of_le (by linarith)] at Y
    dsimp only
    rw [original_reduced z (sin_nonzero (lt_of_lt_of_le A Y.1) (by linarith [Y.2]))]
  have F:(∫y in a..π-a,f y)=∫y in a..π-a,2*y*reduceKernel z y:=by
    have H:=integral_comp_sub_left f (a:=a) (b:=π-a) π
    rw [show π-(π-a)=a by ring] at H
    rw [←H]
    unfold f
    simp_rw [reduced_reflect]
    congr 1;funext y;ring
  have L:(∫y in a..π-a,f y)+∫y in a..π-a,2*y*reduceKernel z y=
      2*π*∫y in a..π-a,reduceKernel z y:=by
    rw [←integral_add I J,←intervalIntegral.integral_const_mul]
    congr 1;funext y;unfold f;ring
  rw [E]
  linarith

def redPrimitive(z y:ℝ):ℝ:=y-(z^2-1)*ct y/2
theorem primitive_deriv(z:ℝ){y:ℝ}(H:sin y≠0):
    HasDerivAt (redPrimitive z) (reduceKernel z y) y:=by
  convert (hasDerivAt_id' y).sub (((ct_deriv H).const_mul (z^2-1)).div_const 2) using 1 <;>
    first | rfl | unfold reduceKernel;ring

theorem exact_circle(z:ℝ){a:ℝ}(A:0<a)(B:a<π/2):
    orderedCut z a=π*(π-2*a+(z^2-1)*ct a):=by
  rw [ordered_to_period z A B]
  have H:∀y∈uIcc a (π-a),HasDerivAt (redPrimitive z) (reduceKernel z y) y:=by
    intro y Y
    rw [uIcc_of_le (by linarith)] at Y
    exact primitive_deriv z (sin_nonzero (lt_of_lt_of_le A Y.1) (by linarith [Y.2]))
  rw [integral_eq_sub_of_hasDerivAt H (reduced_integrable z A B)]
  unfold redPrimitive
  rw [ct_reflect]
  ring

theorem cutoff_subtracted(lam z:ℝ){a:ℝ}(A:0<a)(B:a<π/2):
    oneGluon lam z a-perimeter lam z a=lam/(8*π)*(π-2*a):=by
  unfold oneGluon perimeter
  rw [exact_circle z A B]
  field_simp [pi_ne_zero]
  <;>ring

theorem actual_one_loop(lam z:ℝ):
    Tendsto (fun a=>oneGluon lam z a-perimeter lam z a) (𝓝[>]0) (𝓝 (lam/8)):=by
  have H:ContinuousAt (fun a:ℝ=>lam/(8*π)*(π-2*a)) 0:=by fun_prop
  have T:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:Tendsto (fun a:ℝ=>lam/(8*π)*(π-2*a)) (𝓝[>]0) (𝓝 (lam/8)):=by
    convert T using 1
    congr 1
    field_simp [pi_ne_zero];ring
  apply E.congr'
  have A0:∀ᶠ a in 𝓝 (0:ℝ),a∈Iio (π/2):=Iio_mem_nhds (show (0:ℝ)<π/2 by linarith [pi_pos])
  have A:∀ᶠ a in 𝓝[>] (0:ℝ),a∈Iio (π/2):=A0.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,A] with a a0 a1
  exact (cutoff_subtracted lam z a0 a1).symm

#print axioms exact_circle
#print axioms actual_one_loop
end AdS5CFT4.Localization.OrdinaryWeak
