import AdS5CFT4.Moduli.LLMAngularIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Six-dimensional Green angular mean, with the actual polar weight
sin⁴ θ. Only the generic circle-Poisson integral is reused from LLM.
The power of sin is six-dimensional; at coincident radius the weighted
singularity is removable almost everywhere and remains integrable. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell
open Real Set MeasureTheory Filter
open scoped Topology
open LLM (denAngle angle_positive inv_angular squared_angular)

def kernel(t θ:ℝ):ℝ:=Real.sin θ^4/(1-2*t*Real.cos θ+t^2)^2

theorem angular_mass:(∫θ in (0:ℝ)..π,Real.sin θ^4)=3*π/8:=by
  convert integral_sin_pow_even 2 using 1
  norm_num [Finset.prod_range_succ]
  ring

private theorem half_integral(f:ℝ→ℝ)(ct:Continuous f)
    (sym:∀θ,f (2*π-θ)=f θ):
    (∫θ in (0:ℝ)..2*π,f θ)=2*(∫θ in (0:ℝ)..π,f θ):=by
  have E:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f (2*π)
  simp only [sym,sub_zero,show 2*π-π=π by ring] at E
  rw [←intervalIntegral.integral_add_adjacent_intervals (ct.intervalIntegrable 0 π) (ct.intervalIntegrable π (2*π)),←E]
  ring

private theorem int_add (f g:ℝ→ℝ)(hf:Continuous f)(hg:Continuous g):
    (∫x in (0:ℝ)..π,f x+g x)=(∫x in (0:ℝ)..π,f x)+(∫x in (0:ℝ)..π,g x):=
  intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)
private theorem int_sub (f g:ℝ→ℝ)(hf:Continuous f)(hg:Continuous g):
    (∫x in (0:ℝ)..π,f x-g x)=(∫x in (0:ℝ)..π,f x)-(∫x in (0:ℝ)..π,g x):=
  intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

private theorem inv_half {a b d:ℝ}(hb:0≤b)(ab:b<a)(dp:0<d)(sq:d^2=a^2-b^2):
    (∫θ in (0:ℝ)..π,(denAngle a b θ)⁻¹)=π/d:=by
  have C:Continuous (fun θ=>(denAngle a b θ)⁻¹):=by
    unfold denAngle
    fun_prop (disch:=exact fun θ=>(angle_positive hb ab θ).ne')
  have H:=half_integral _ C (by intro θ;simp [denAngle,cos_sub])
  rw [inv_angular hb ab dp sq] at H
  linear_combination (-1/2:ℝ)*H

private theorem inv_sq_half {a b d:ℝ}(hb:0≤b)(ab:b<a)(dp:0<d)(sq:d^2=a^2-b^2):
    (∫θ in (0:ℝ)..π,1/(denAngle a b θ)^2)=π*a/d^3:=by
  have C:Continuous (fun θ=>1/(denAngle a b θ)^2):=by
    unfold denAngle
    fun_prop (disch:=exact fun θ=>pow_ne_zero _ (angle_positive hb ab θ).ne')
  have H:=half_integral _ C (by intro θ;simp [denAngle,cos_sub])
  rw [(squared_angular hb ab dp sq).1] at H
  linear_combination (-1/2:ℝ)*H

private theorem first_den_moment(a b:ℝ):
    (∫θ in (0:ℝ)..π,denAngle a b θ)=π*a:=by
  unfold denAngle
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_cos.const_mul b).intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos]
  simp

private theorem second_den_moment(a b:ℝ):
    (∫θ in (0:ℝ)..π,(denAngle a b θ)^2)=π*(a^2+b^2/2):=by
  have E(θ:ℝ):(denAngle a b θ)^2=a^2-2*a*b*Real.cos θ+b^2*Real.cos θ^2:=by unfold denAngle;ring
  simp_rw [E]
  rw [int_add (fun θ=>a^2-2*a*b*cos θ) (fun θ=>b^2*cos θ^2) (by fun_prop) (by fun_prop),
    int_sub (fun _=>a^2) (fun θ=>2*a*b*cos θ) continuous_const (by fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_cos,integral_cos_sq]
  simp
  ring

private theorem polar_division {a b d:ℝ}(bp:0<b)(ab:b<a)(dp:0<d)(sq:d^2=a^2-b^2)(θ:ℝ):
    b^4*(Real.sin θ^4/(denAngle a b θ)^2)=
      (denAngle a b θ)^2-4*a*denAngle a b θ+(4*a^2+2*d^2)-
       4*a*d^2*(denAngle a b θ)⁻¹+d^4*(1/(denAngle a b θ)^2):=by
  have P:0<denAngle a b θ:=angle_positive bp.le ab θ
  rw [show Real.sin θ^4=(1-Real.cos θ^2)^2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
  field_simp [P.ne']
  unfold denAngle
  rw [show d^4=(d^2)^2 by ring,sq]
  ring

theorem interior_shell_integral {t:ℝ}(tp:0≤t)(tl:t<1):
    (∫θ in (0:ℝ)..π,kernel t θ)=3*π/8:=by
  by_cases z:t=0
  · subst t;simpa [kernel] using angular_mass
  let a:ℝ:=1+t^2
  let b:ℝ:=2*t
  let d:ℝ:=1-t^2
  have tn:0<t:=lt_of_le_of_ne tp (Ne.symm z)
  have bp:0<b:=by unfold b;positivity
  have ab:b<a:=by unfold a b;nlinarith [sq_pos_of_ne_zero (show t-1≠0 by linarith)]
  have dp:0<d:=by unfold d;nlinarith [mul_pos (sub_pos.mpr tl) (show 0<1+t by linarith)]
  have sq:d^2=a^2-b^2:=by unfold a b d;ring
  have P:=angle_positive bp.le ab
  let D:=denAngle a b
  have C:Continuous D:=by unfold D denAngle;fun_prop
  have I:Continuous (fun θ=>(D θ)⁻¹):=C.inv₀ (fun θ=>(P θ).ne')
  have J:Continuous (fun θ=>1/(D θ)^2):=by
    exact continuous_const.div (C.pow 2) (fun θ=>pow_ne_zero 2 (P θ).ne')
  have E:(b^4)*(∫θ in (0:ℝ)..π,kernel t θ)=
       ∫θ in (0:ℝ)..π,(D θ)^2-4*a*D θ+(4*a^2+2*d^2)-
       4*a*d^2*(D θ)⁻¹+d^4*(1/(D θ)^2):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    have R:=polar_division bp ab dp sq θ
    simp only [kernel]
    rw [show 1-2*t*cos θ+t^2=1+t^2-2*t*cos θ by ring]
    simpa [D,denAngle,a,b] using R
  rw [int_add (fun θ=>D θ^2-4*a*D θ+(4*a^2+2*d^2)-4*a*d^2*(D θ)⁻¹)
      (fun θ=>d^4*(1/(D θ)^2))
      ((((C.pow 2).sub (C.const_mul (4*a))).add continuous_const).sub (I.const_mul (4*a*d^2)))
      (J.const_mul (d^4)),
    int_sub (fun θ=>D θ^2-4*a*D θ+(4*a^2+2*d^2)) (fun θ=>4*a*d^2*(D θ)⁻¹)
      (((C.pow 2).sub (C.const_mul (4*a))).add continuous_const) (I.const_mul (4*a*d^2)),
    int_add (fun θ=>D θ^2-4*a*D θ) (fun _=>4*a^2+2*d^2) ((C.pow 2).sub (C.const_mul (4*a))) continuous_const,
    int_sub (fun θ=>D θ^2) (fun θ=>4*a*D θ) (C.pow 2) (C.const_mul (4*a)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at E
  change b^4*(∫θ in (0:ℝ)..π,kernel t θ)=
    (∫θ in (0:ℝ)..π,(denAngle a b θ)^2)-4*a*(∫θ in (0:ℝ)..π,denAngle a b θ)+
    (π-0)*(4*a^2+2*d^2)-4*a*d^2*(∫θ in (0:ℝ)..π,(denAngle a b θ)⁻¹)+
    d^4*(∫θ in (0:ℝ)..π,1/(denAngle a b θ)^2) at E
  rw [first_den_moment,second_den_moment,inv_half bp.le ab dp sq,inv_sq_half bp.le ab dp sq] at E
  have En:b^4*(∫θ in (0:ℝ)..π,kernel t θ)=b^4*(3*π/8):=by
    rw [E]
    field_simp [dp.ne']
    dsimp [a,b,d]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ bp.ne') En

theorem edge_kernel_value {θ:ℝ}(ht:θ∈Ioo (0:ℝ) π):
    kernel 1 θ=(1+Real.cos θ)^2/4:=by
  have ne:Real.cos θ≠1:=by
    intro h
    exact ht.1.ne' ((cos_eq_one_iff_of_lt_of_lt (show -(2*π)<θ by linarith [ht.1,Real.pi_pos])
      (show θ<2*π by linarith [ht.2,Real.pi_pos])).mp h)
  unfold kernel
  rw [show Real.sin θ^4=(1-Real.cos θ^2)^2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
  rw [show 1-2*(1:ℝ)*Real.cos θ+1^2=2*(1-Real.cos θ) by ring]
  field_simp [sub_ne_zero.mpr ne.symm]
  ring

theorem edge_integrable:IntervalIntegrable (kernel 1) volume 0 π:=by
  apply (intervalIntegrable_congr_uIoo _).mpr
  · exact (show Continuous (fun θ:ℝ=>(1+Real.cos θ)^2/4) by fun_prop).intervalIntegrable ..
  · intro θ ht
    exact edge_kernel_value (by simpa [uIoo_of_le Real.pi_pos.le] using ht)

theorem edge_shell_integral:(∫θ in (0:ℝ)..π,kernel 1 θ)=3*π/8:=by
  have E:(∫θ in (0:ℝ)..π,kernel 1 θ)=∫θ in (0:ℝ)..π,(1+Real.cos θ)^2/4:=by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    exact fun θ h=>edge_kernel_value h
  rw [E]
  have J(θ:ℝ):(1+Real.cos θ)^2/4=(1+2*Real.cos θ+Real.cos θ^2)/4:=by ring
  simp_rw [J]
  rw [intervalIntegral.integral_div,
    int_add (fun θ=>1+2*cos θ) (fun θ=>cos θ^2) (by fun_prop) (by fun_prop),
    int_add (fun _=>1) (fun θ=>2*cos θ) continuous_const (by fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos,integral_cos_sq]
  simp
  ring

#print axioms interior_shell_integral
#print axioms edge_integrable
#print axioms edge_shell_integral
end AdS5CFT4.Moduli.Multi.Shell
