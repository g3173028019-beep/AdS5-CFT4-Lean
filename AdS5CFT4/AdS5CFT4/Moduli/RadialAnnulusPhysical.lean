import AdS5CFT4.Moduli.RadialAnnulusRiccati
/-! Bind the log-coordinate solution to the true radial
Euler-Lagrange of the original Euclidean AdS5 scalar action.
The original quadratic canonical momentum is read by genuine
local derivatives of the previously verified action density. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real

theorem actual_gradient_variation(L m2 q z f df:ℝ):
    HasDerivAt (radialDensity L m2 q z f) (L^3/z^3*df) df:=by
  unfold radialDensity
  convert ((((hasDerivAt_id' df).pow 2).add_const ((q+m2*L^2/z^2)*f^2)).const_mul
    (L^3/(2*z^3))) using 1
  norm_num
  ring

theorem actual_field_variation(L m2 q z f df:ℝ):
    HasDerivAt (fun u=>radialDensity L m2 q z u df) (L^3/z^3*(q+m2*L^2/z^2)*f) f:=by
  unfold radialDensity
  convert (((((hasDerivAt_id' f).pow 2).const_mul (q+m2*L^2/z^2)).const_add (df^2)).const_mul
    (L^3/(2*z^3))) using 1
  norm_num
  ring

theorem actual_second_field_jet {nu q:ℝ}(F:Solution nu q){z:ℝ}(zp:0<z):
    HasDerivAt (originalGrad F.toProfile)
      (2*F.val (log z)+3*F.d (log z)+potential nu q (log z)*F.val (log z)) z:=by
  have C:=Real.hasDerivAt_log zp.ne'
  have A:=(F.jet (log z)).comp z C
  have B:=(F.second (log z)).comp z C
  have J:=(hasDerivAt_id' z).fun_mul ((A.const_mul 2).fun_add B)
  convert J using 1
  · rfl
  · simp [Function.comp_def]
    field_simp [zp.ne'] <;>ring

theorem exact_original_KG {L m2 nu q z:ℝ}(Lp:0<L)(zp:0<z)
    (massRelation:nu^2=4+m2*L^2)(F:Solution nu q):
    z^2*deriv (originalGrad F.toProfile) z-3*z*originalGrad F.toProfile z-
      (q*z^2+m2*L^2)*originalField F.toProfile z=0:=by
  rw [(actual_second_field_jet F zp).deriv]
  unfold originalField originalGrad potential
  rw [massRelation,show exp (2*log z)=z^2 by rw [show 2*log z=log z+log z by ring,exp_add,exp_log zp,pow_two]]
  ring

theorem exact_original_EL {L m2 nu q z:ℝ}(Lp:0<L)(zp:0<z)
    (massRelation:nu^2=4+m2*L^2)(F:Solution nu q):
    deriv (fun u=>canonicalMomentum L u F.toProfile) z=
      L^3/z^3*(q+m2*L^2/z^2)*originalField F.toProfile z:=by
  have J:HasDerivAt (fun u:ℝ=>L^3/u^3) (-(3*L^3)/z^4) z:=by
    convert ((hasDerivAt_const z (L^3)).fun_div ((hasDerivAt_id' z).pow 3)
      (pow_ne_zero _ zp.ne')) using 1
    norm_num
    field_simp [zp.ne'] <;>ring
  have B:=J.fun_mul (actual_second_field_jet F zp)
  change deriv (fun u=>L^3/u^3*originalGrad F.toProfile u) z=_
  rw [B.deriv]
  have H:=exact_original_KG Lp zp massRelation F
  rw [(actual_second_field_jet F zp).deriv] at H
  field_simp [zp.ne']
  linear_combination H

#print axioms actual_gradient_variation
#print axioms actual_field_variation
#print axioms exact_original_KG
#print axioms exact_original_EL
end AdS5CFT4.Moduli.RadialAnnulus
