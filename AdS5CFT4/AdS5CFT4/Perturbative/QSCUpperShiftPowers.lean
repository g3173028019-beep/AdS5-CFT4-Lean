import AdS5CFT4.Perturbative.QSCAsymptoticShiftChart

/-! Exact principal complex-power factorization for two
actual upper-half-plane rapidities. No replacement by
positive-real asymptotics along the vertical orbit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set Real
set_option backward.isDefEq.respectTransparency false

theorem upper_nonzero(z:ℂ)(H:0<z.im):z≠0:=by
  intro Z
  rw [Z,zero_im] at H
  exact lt_irrefl _ H

theorem upper_arg_div(a b:ℂ)(A:0<a.im)(B:0<b.im):
    (a/b).arg=a.arg-b.arg:=by
  have U:0≤a.arg:=arg_nonneg_iff.mpr A.le
  have V:0≤b.arg:=arg_nonneg_iff.mpr B.le
  have W:a.arg<π:=arg_lt_pi_iff.mpr (Or.inr A.ne')
  have X:b.arg<π:=arg_lt_pi_iff.mpr (Or.inr B.ne')
  have Y:a.arg-b.arg∈Set.Ioc (-π) π:=⟨by linarith,by linarith⟩
  have J:=arg_div_coe_angle (upper_nonzero a A) (upper_nonzero b B)
  rw [←Real.Angle.coe_sub] at J
  have K:=congrArg Real.Angle.toReal J
  rw [arg_coe_angle_toReal_eq_arg,Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr Y] at K
  exact K

theorem upper_power_ratio(a b:ℂ)(A:0<a.im)(B:0<b.im)(s:ℂ):
    a^s=b^s*(a/b)^s:=by
  have H:b.arg+(a/b).arg∈Set.Ioc (-π) π:=by
    rw [upper_arg_div _ _ A B,show b.arg+(a.arg-b.arg)=a.arg by ring]
    exact arg_mem_Ioc _
  have J:=mul_cpow H s
  have K:b*(a/b)=a:=by field_simp [upper_nonzero b B]
  rw [K] at J
  exact J

theorem upper_shift_power(z c s:ℂ)(Z:0<z.im)(U:0<(z+c).im):
    (z+c)^s=z^s*(1+c*z⁻¹)^s:=by
  have E:(z+c)/z=1+c*z⁻¹:=by field_simp [upper_nonzero z Z]
  simpa only [E] using upper_power_ratio (z+c) z U Z s

theorem inverse_shift_coord(z c:ℂ)(Z:z≠0):
    (z+c)⁻¹=wShift c z⁻¹:=by
  unfold wShift
  by_cases T:z+c=0
  · rw [T,inv_zero]
    have E:1+c*z⁻¹=0:=by field_simp [Z];linear_combination T
    simp [E]
  · have N:1+c*z⁻¹≠0:=by
      intro J
      apply T
      field_simp [Z] at J
      linear_combination J
    field_simp [Z,T,N]

#print axioms upper_power_ratio
#print axioms upper_shift_power
#print axioms inverse_shift_coord
end AdS5CFT4.Perturbative.QSC.MixedQ
