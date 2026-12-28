import AdS5CFT4.Gauge.CurrentHorizonIndicial
import AdS5CFT4.Gauge.RDiffusionPhysical
/-! Longitudinal electric charge is not the transverse potential.
Use the independently derived original Gauss/evolution rows
S=s(qQ−fQ'), S'=−s(qQ'+κQ), s=H/r. The true compact horizon
coefficient differs in both the regular-singular derivative and
the constant charge term. Only local Taylor obstructions. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentHorizon.Longitudinal
open Real Complex PowerSeries
open scoped PowerSeries
open AdS5CFT4.Gauge.CurrentHorizon (P horizonQ)
open AdS5CFT4.Gauge.TensorMomentum.Frobenius (indicial lowP)
def Q(q x:ℂ):ℂ:= -1+5*(1-x)^4+2*q*(1-x)
def R(q κ x:ℂ):ℂ:= -q-κ*(1-x)
def row(q κ x A D DD:ℂ):ℂ:=P x*DD+Q q x*D+R q κ x*A
/-- Actual derivative of the compact electric flux, for an arbitrary
twice differentiable radial charge. The physical q and κ conventions
are the same as in RDiffusionPhysical, no division by the vanishing
horizon lapse. -/
def chargeSource(q:ℂ)(Y D:ℝ→ℂ)(s:ℝ):ℂ:=(s:ℂ)*(q*Y s-(1-(s:ℂ)^4)*D s)
theorem actual_source_jet(q:ℂ){s:ℝ}{Y D:ℝ→ℂ}{DD:ℂ}
    (A:HasDerivAt Y (D s) s)(B:HasDerivAt D DD s):
    HasDerivAt (chargeSource q Y D)
      (q*Y s+((s:ℂ)*q-1+5*(s:ℂ)^4)*D s-(s:ℂ)*(1-(s:ℂ)^4)*DD) s:=by
  have S:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 s:=(hasDerivAt_id' s).ofReal_comp
  have J:=S.mul ((A.const_mul q).sub (((hasDerivAt_const s (1:ℂ)).sub (S.pow 4)).mul B))
  apply J.congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply] <;> norm_num <;>ring
theorem actual_charge_row(q κ:ℂ){s:ℝ}{Y D:ℝ→ℂ}{DD:ℂ}
    (A:HasDerivAt Y (D s) s)(B:HasDerivAt D DD s):
    (deriv (chargeSource q Y D) s= -(s:ℂ)*(q*D s+κ*Y s))↔
      row q κ (1-(s:ℂ)) (Y s) (-D s) DD=0:=by
  rw [(actual_source_jet q A B).deriv]
  unfold row P Q R;constructor <;>intro H <;>linear_combination -H
def lowQ(q:ℂ):ℂ⟦X⟧:=C (-20-2*q)*X+C 30*X^2-C 20*X^3+C 5*X^4
def lowR(q κ:ℂ):ℂ⟦X⟧:=C (-q-κ)+C κ*X
def residual(q κ:ℂ)(Y:ℂ⟦X⟧):ℂ⟦X⟧:=
  C 4*X*derivative (derivative Y)+C (4+2*q)*derivative Y+
    (lowP*derivative (derivative Y)+lowQ q*derivative Y+lowR q κ*Y)
theorem actual_Q_expansion(q x:ℂ):
    Q q x=4+2*q+(-20-2*q)*x+30*x^2-20*x^3+5*x^4:=by unfold Q;ring
theorem actual_R_expansion(q κ x:ℂ):R q κ x= -q-κ+κ*x:=by unfold R;ring
def hMatrix(n:ℕ)(κ:ℂ):Matrix (Fin n) (Fin n) ℂ:=
   fun i j=>coeff i.val (residual (horizonQ n) κ (monomial j.val 1))
theorem residual_constant(q κ:ℂ):residual q κ (1:ℂ⟦X⟧)=lowR q κ:=by simp [residual]
theorem residual_linear(q κ:ℂ):residual q κ X=C (4+2*q)+lowQ q+lowR q κ*X:=by simp [residual,add_assoc]
theorem level_one_det(κ:ℂ):(hMatrix 1 κ).det=2-κ:=by
  rw [Matrix.det_fin_one]
  change coeff 0 (residual (horizonQ 1) κ (monomial 0 1))=_
  rw [monomial_zero_eq_C_apply,map_one,residual_constant]
  norm_num [lowR,horizonQ,coeff_C_mul,coeff_C,coeff_X]
theorem level_two_det(κ:ℂ):(hMatrix 2 κ).det=κ^2+8*κ-32:=by
  have A:hMatrix 2 κ 0 0=4-κ:=by
    change coeff 0 (residual (horizonQ 2) κ (monomial 0 1))=_
    rw [monomial_zero_eq_C_apply,map_one,residual_constant]
    norm_num [lowR,horizonQ,coeff_C_mul,coeff_C,coeff_X]
  have C1:hMatrix 2 κ 1 0=κ:=by
    change coeff 1 (residual (horizonQ 2) κ (monomial 0 1))=_
    rw [monomial_zero_eq_C_apply,map_one,residual_constant]
    norm_num [lowR,horizonQ,coeff_C_mul,coeff_C,coeff_X]
  have B:hMatrix 2 κ 0 1= -4:=by
    change coeff 0 (residual (horizonQ 2) κ (monomial 1 1))=_
    rw [←X_eq,residual_linear]
    norm_num [lowQ,lowR,horizonQ,add_mul,sub_mul,mul_assoc,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
  have D:hMatrix 2 κ 1 1= -8-κ:=by
    change coeff 1 (residual (horizonQ 2) κ (monomial 1 1))=_
    rw [←X_eq,residual_linear]
    norm_num [lowQ,lowR,horizonQ,add_mul,sub_mul,mul_assoc,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,pow_succ]
    ring
  rw [Matrix.det_fin_two,A,B,C1,D];ring
theorem level_one_root(κ:ℂ):(hMatrix 1 κ).det=0↔κ=2:=by
  rw [level_one_det,sub_eq_zero,eq_comm]
theorem level_two_roots(κ:ℂ):(hMatrix 2 κ).det=0↔
    κ= -4+4*(Real.sqrt 3:ℂ)∨κ= -4-4*(Real.sqrt 3:ℂ):=by
  have S:(Real.sqrt 3:ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have E:κ^2+8*κ-32=(κ-(-4+4*(Real.sqrt 3:ℂ)))*(κ-(-4-4*(Real.sqrt 3:ℂ))):=by
    linear_combination 16*S
  rw [level_two_det,E,mul_eq_zero,sub_eq_zero,sub_eq_zero]
#print axioms actual_charge_row
#print axioms level_one_root
#print axioms level_two_roots
end AdS5CFT4.Gauge.CurrentHorizon.Longitudinal
