import AdS5CFT4.Gauge.CurrentHorizonMaxwell
import AdS5CFT4.Gauge.TensorHorizonFrobenius
/-! Local formal obstruction at lower-half-plane Matsubara values of
the original transverse Maxwell row. Same P and indicial derivative
as tensor, but genuinely different Q and R (power of warp). -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentHorizon
open Real Complex PowerSeries
open scoped PowerSeries
open AdS5CFT4.Gauge.TensorMomentum.Frobenius (indicial indicial_matsubara lowP)

def lowQ(q:ℂ):ℂ⟦X⟧:=C (-12-2*q)*X+C 18*X^2-C 12*X^3+C 3*X^4
def lowR(q κ:ℂ):ℂ⟦X⟧:=C (q-κ)+C κ*X
def lowerOp(q κ:ℂ)(Y:ℂ⟦X⟧):ℂ⟦X⟧:=
  lowP*derivative (derivative Y)+lowQ q*derivative Y+lowR q κ*Y
def residual(q κ:ℂ)(Y:ℂ⟦X⟧):ℂ⟦X⟧:=
  C 4*X*derivative (derivative Y)+C (4+2*q)*derivative Y+lowerOp q κ Y
theorem actual_P_expansion(x:ℂ):P x=4*x-10*x^2+10*x^3-5*x^4+x^5:=by unfold P;ring
theorem actual_Q_expansion(q x:ℂ):
    Q q x=4+2*q+(-12-2*q)*x+18*x^2-12*x^3+3*x^4:=by unfold Q;ring
theorem actual_R_expansion(q κ x:ℂ):R q κ x=q-κ+κ*x:=by unfold R;ring
theorem residual_coeff(q κ:ℂ)(Y:ℂ⟦X⟧)(m:ℕ):
    coeff m (residual q κ Y)=indicial q m*coeff (m+1) Y+coeff m (lowerOp q κ Y):=by
  unfold residual indicial
  rw [mul_assoc (C 4),map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_derivative]
  cases m with
  | zero => simp only [coeff_zero_X_mul,zero_mul,zero_add,Nat.zero_add,Nat.cast_one,mul_one,one_mul] <;>ring
  | succ m =>
    have h:1≤m+1:=by omega
    rw [←pow_one X,coeff_X_pow_mul',if_pos h,show m+1-1=m by omega,coeff_derivative,coeff_derivative]
    push_cast;ring
def horizonQ(n:ℕ):ℂ:= -(2:ℂ)*n
def hMatrix(n:ℕ)(κ:ℂ):Matrix (Fin n) (Fin n) ℂ:=
   fun i j=>coeff i.val (residual (horizonQ n) κ (monomial j.val 1))
theorem residual_constant (q κ:ℂ):residual q κ (1:ℂ⟦X⟧)=lowR q κ:=by simp [residual,lowerOp]
theorem residual_linear (q κ:ℂ):
    residual q κ X=C (4+2*q)+lowQ q+lowR q κ*X:=by simp [residual,lowerOp,add_assoc]
theorem level_one_det (κ:ℂ):(hMatrix 1 κ).det= -2-κ:=by
  rw [Matrix.det_fin_one]
  change coeff 0 (residual (horizonQ 1) κ (monomial 0 1))=_
  rw [monomial_zero_eq_C_apply,map_one,residual_constant]
  norm_num [lowR,horizonQ,coeff_C_mul,coeff_C,coeff_X]
theorem level_two_det (κ:ℂ):(hMatrix 2 κ).det=κ^2+16*κ+32:=by
  have A:hMatrix 2 κ 0 0= -4-κ:=by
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
theorem level_one_root (κ:ℂ):(hMatrix 1 κ).det=0↔κ= -2:=by
  rw [level_one_det];constructor <;>intro h <;>linear_combination -h
theorem level_two_roots (κ:ℂ):(hMatrix 2 κ).det=0↔
    κ= -8+4*(Real.sqrt 2:ℂ)∨κ= -8-4*(Real.sqrt 2:ℂ):=by
  have S:(Real.sqrt 2:ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have E:κ^2+16*κ+32=(κ-(-8+4*(Real.sqrt 2:ℂ)))*(κ-(-8-4*(Real.sqrt 2:ℂ))):=by
    linear_combination 16*S
  rw [level_two_det,E,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem level_two_distinct :
    (-8+4*(Real.sqrt 2:ℂ))≠(-8-4*(Real.sqrt 2:ℂ)):=by
  intro E
  have Z:(Real.sqrt 2:ℂ)=0:=by linear_combination E/8
  exact (Real.sqrt_ne_zero'.mpr (by norm_num)) (ofReal_eq_zero.mp Z)
#print axioms residual_coeff
#print axioms level_one_root
#print axioms level_two_roots
#print axioms level_two_distinct
end AdS5CFT4.Gauge.CurrentHorizon
