import AdS5CFT4.Localization.WilsonBoundaryDressingAnalytic
/-! Bind our measured uniform circle coordinate to the actual
complex contour integral with the correct -1/(2πi) orientation
for the (z-x)^{-1} convention. The varying-radius contour is
holomorphic off its own sphere. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z)
open CuspLaurent (char)
open SchurGas (circle)

def Cauchy(g r:ℝ)(x:ℂ):ℂ:=∮v in C(0,r),(v-x)⁻¹*logS g v
def Pr(g r:ℝ)(x:ℂ):ℂ:=-(2*π*I:ℂ)⁻¹*Cauchy g r x

lemma unit_circleMap(t:ℝ):circleMap (0:ℂ) 1 (2*π*t)=z t:=by
  unfold circleMap z char
  push_cast
  simp
  congr 1
  ring

lemma P_binding(g:ℝ)(x:ℂ):P g x=Pr g 1 x:=by
  unfold P circle
  rw [←intervalIntegral.integral_of_le zero_le_one]
  unfold Pr Cauchy circleIntegral
  simp only [deriv_circleMap,smul_eq_mul]
  let f:ℝ→ℂ:=fun t=>circleMap 0 1 t*I*((circleMap 0 1 t-x)⁻¹*logS g (circleMap 0 1 t))
  have H:=intervalIntegral.integral_comp_mul_left (f:=f) (a:=(0:ℝ)) (b:=1) (by positivity :2*π≠0)
  rw [mul_zero,mul_one,Complex.real_smul] at H
  change _= -(2*π*I:ℂ)⁻¹*∫t in 0..2*π,f t
  have K:(∫t in (0:ℝ)..1,f (2*π*t))= -I*(∫t in (0:ℝ)..1,density g x t):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold f density
    dsimp only
    rw [unit_circleMap,logS_bind,show z t-x= -(x-z t) by ring,inv_neg,div_eq_mul_inv]
    ring
  rw [K] at H
  push_cast at H
  have E:(∫t in (0:ℝ)..2*π,f t)= (2*π:ℂ)*(-I)*(∫t in (0:ℝ)..1,density g x t):=by
    have J:(2*π:ℂ)≠0:=mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have T: (2*π:ℂ)*(-I)*(∫t in (0:ℝ)..1,density g x t)=∫t in (0:ℝ)..2*π,f t:=by
      calc
        _=(2*π:ℂ)*(-I*(∫t in (0:ℝ)..1,density g x t)):=by ring
        _=_:=by rw [H,←mul_assoc,mul_inv_cancel₀ J,one_mul]
    exact T.symm
  rw [E]
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero]
  <;> ring

lemma circleLog_int(g r:ℝ)(R:0<r)
    (H:sphere (0:ℂ) r ⊆ good g):CircleIntegrable (logS g) 0 r:=by
  apply ContinuousOn.circleIntegrable'
  rw [abs_of_pos R]
  exact fun v V=>(good_analytic g (H V)).continuousAt.continuousWithinAt

theorem Pr_holomorphic(g r:ℝ)(R:0<r)
    (H:sphere (0:ℂ) r ⊆ good g){x:ℂ}(X:‖x‖≠r):DifferentiableAt ℂ (Pr g r) x:=by
  have U:x∉sphere (0:ℂ) |r|:=by simpa [mem_sphere,abs_of_pos R] using X
  have D:=Complex.hasDerivAt_circleIntegral_sub_inv_smul (circleLog_int g r R H) U
  unfold Pr Cauchy
  exact (D.const_mul _).differentiableAt

#print axioms P_binding
#print axioms Pr_holomorphic
end AdS5CFT4.Localization.BoundaryDressing
