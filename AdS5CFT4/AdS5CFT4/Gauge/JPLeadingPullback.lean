import AdS5CFT4.Gauge.JPLeadingScaling
/-! Verify the actual diagonal coordinate pullback of the supplied
JP asymptotic metric, before taking the local dilation limit.
Original Milne rapidity factor τ² is kept. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real
def oldCoefficient(s τ z:ℝ)(i:Fin 4):ℝ:=
  exp (profile s (delta s*(z/lambda s τ)^4) i)/z^2*(if i=1 then τ^2 else 1)
def tangentDilation(s τ0:ℝ)(i:Fin 4):ℝ:=if i=1 then slow s τ0 else lambda s τ0
theorem v_power_inverse {s x:ℝ}(xp:0<x):
    1/(v s x)^2=exp (-log (x/delta s)/2):=by
  unfold v
  rw [←exp_nat_mul,one_div,←exp_neg]
  norm_num
  congr 1;ring
theorem actual_diagonal_pullback {s τ0 t x:ℝ}(tp:0<τ0)(xp:0<x)(up:0<u (slow s τ0,t,x))(i:Fin 4):
    tangentDilation s τ0 i^2*oldCoefficient s (τ0+lambda s τ0*t) (lambda s τ0*v s x) i =
      moveFactor s (slow s τ0,t,x) i:=by
  unfold oldCoefficient
  rw [true_scaled_argument tp xp up]
  have V:=v_power_inverse (s:=s) xp
  have U:τ0+lambda s τ0*t=τ0*u (slow s τ0,t,x):=by unfold u slow;norm_num;field_simp [tp.ne']
  rw [U]
  unfold tangentDilation moveFactor
  have Z:exp (profile s (xeff s (slow s τ0,t,x)) i-log (x/delta s)/2)=
      exp (profile s (xeff s (slow s τ0,t,x)) i)/(v s x)^2:=by
    rw [exp_sub,div_eq_mul_inv,← exp_neg,show -(log (x/delta s)/2)= -log (x/delta s)/2 by ring,← V,div_eq_mul_inv,one_mul]
    exact (div_eq_mul_inv _ _).symm
  rw [Z]
  have L:0<lambda s τ0:=exp_pos _
  have W:0<v s x:=exp_pos _
  split_ifs <;>unfold slow <;>field_simp [tp.ne',L.ne',W.ne'] <;>ring
-- The radial pullback uses the actual derivative of the coordinate,
-- not a chosen metric factor.
theorem actual_radial_pullback {s τ0 x:ℝ}(xp:0<x):
    deriv (fun y=>lambda s τ0*v s y) x^2/(lambda s τ0*v s x)^2=(1/(4*x))^2:=by
  have L:0<lambda s τ0:=exp_pos _
  have W:0<v s x:=exp_pos _
  rw [((true_v_jet (s:=s) xp).const_mul (lambda s τ0)).deriv]
  field_simp [xp.ne',L.ne',W.ne']
  <;>ring
#print axioms actual_diagonal_pullback
#print axioms actual_radial_pullback
end AdS5CFT4.Gauge.JP
