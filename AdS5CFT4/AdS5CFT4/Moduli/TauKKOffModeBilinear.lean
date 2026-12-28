import AdS5CFT4.Moduli.TauKKOffModeNorm
/-! Genuine complex bilinear, rather than Hermitian, derivative
of the sphere harmonic in the nonlinear tau wave map. -/
noncomputable section
namespace AdS5CFT4.Moduli.TauOffMode
open AdS5CFT4.Protected KK.ThreeForm KK.InternalTwo
open Finset Complex
open scoped BigOperators ComplexConjugate

lemma ambient_polar_square:(∑i:Axis,(ambientPol i)^2)=0:=by
  unfold ambientPol
  simp_rw [div_pow]
  rw [←sum_div]
  have E:(∑i:Axis,(KK.ThreeForm.polar i)^2)=0:=by
    simpa [RoundFive.scalar,pow_two] using KK.ThreeForm.polar_null
  rw [E,zero_div]

theorem ambient_gradient_one(s:RoundFive.S)(i:Axis):gradient 1 s i=ambientPol i:=by
  have E:=gradient_read 0 s i
  simpa [ambientField] using E

theorem actual_bilinear_tangent(s:RoundFive.S):
    (∑i:Axis,(tangentGradient 1 s i)^2)= -Y s^2:=by
  have R:normalComponent (sphereCart s) (gradient 1 s)=Y s:=by
    simpa [Y] using radial_gradient_read 0 s
  have B:(∑i:Axis,(sphereCart s i:ℂ)*ambientPol i)=Y s:=by
    unfold normalComponent at R
    simpa [ambient_gradient_one] using R
  have Q:(∑i:Axis,(sphereCart s i:ℂ)^2)=1:=by exact_mod_cast sphere_unit_norm s
  unfold tangentGradient
  simp_rw [R,ambient_gradient_one,sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,ambient_polar_square]
  have E:(∑i:Axis,2*ambientPol i*((sphereCart s i:ℂ)*Y s))=2*Y s*Y s:=by
    calc
      _=∑i:Axis,(2*Y s)*((sphereCart s i:ℂ)*ambientPol i):=by
        apply sum_congr rfl;intro i _;ring
      _=_:=by rw [←mul_sum,B]
  have F:(∑i:Axis,((sphereCart s i:ℂ)*Y s)^2)=Y s^2:=by
    simp_rw [mul_pow]
    rw [←sum_mul,Q,one_mul]
  rw [E,F]
  ring

#print axioms actual_bilinear_tangent
end AdS5CFT4.Moduli.TauOffMode
