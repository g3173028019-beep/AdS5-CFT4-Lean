import AdS5CFT4.Protected.GlobalCoulombCumulative
/-! The original regular Gauss flux has F/x continuous at the
origin. The Coulomb inverse radial Maxwell weight reduces to
(1/2)∫(F/x)²dx, x∈[0,1]. A genuine polynomial antiderivative
evaluates this without assuming integrability of a singular endpoint. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoulomb
open Real MeasureTheory
open scoped Interval

def energyDensity(n:ℕ)(x:ℝ):ℝ:=(regular n x)^2/2

def auxiliary(n:ℕ)(x:ℝ):ℝ:=
 -((1-x)^(n+1))/((n:ℝ)+1)+((n:ℝ)+2)*(1-x)^(2*n+2)/(2*(n:ℝ)+2)-
 ((n:ℝ)+1)*(1-x)^(2*n+3)/(2*(n:ℝ)+3)

def primitive(n:ℕ)(x:ℝ):ℝ:=
 -x*(regular n x)^2/2+((n:ℝ)+1)*(n+2)*auxiliary n x

lemma auxiliary_derivative(n:ℕ)(x:ℝ):
 HasDerivAt (auxiliary n) ((1-x)^n*flux n x) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 have E:=(((D.pow (n+1)).neg.div_const ((n:ℝ)+1)).add
   (((D.pow (2*n+2)).const_mul ((n:ℝ)+2)).div_const (2*(n:ℝ)+2))).sub
   (((D.pow (2*n+3)).const_mul ((n:ℝ)+1)).div_const (2*(n:ℝ)+3))
 convert E using 1
 · funext t;rfl
 · simp only [flux,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.add_sub_cancel,
      mul_neg,neg_mul,one_mul,neg_neg]
   rw [show 2*n+2-1=n+(n+1) by omega,show 2*n+3-1=n+(n+2) by omega]
   rw [pow_add (1-x) n (n+1),pow_add (1-x) n (n+2),pow_succ (1-x) (n+1)]
   field_simp [show (n:ℝ)+1≠0 by positivity,show 2*(n:ℝ)+2≠0 by positivity,
      show 2*(n:ℝ)+3≠0 by positivity]
   ring

theorem primitive_derivative(n:ℕ)(x:ℝ):
 HasDerivAt (primitive n) (energyDensity n x) x:=by
 have D:= (regular_differentiable n x).hasDerivAt
 have Q:HasDerivAt (fun t=>t*regular n t) (regular n x+x*deriv (regular n) x) x:=by
   convert (hasDerivAt_id x).mul D using 1 <;> first | rfl | simp
 rw [show (fun t=>t*regular n t)=flux n from funext (origin_regular n)] at Q
 have H:regular n x+x*deriv (regular n) x=rho n x:=
   Q.deriv.symm.trans (actual_flux_derivative n x).deriv
 have E:=((((hasDerivAt_id x).neg.mul (D.pow 2)).div_const 2)).add
   ((auxiliary_derivative n x).const_mul (((n:ℝ)+1)*(n+2)))
 convert E using 1
 · funext t;rfl
 · simp only [energyDensity,id_eq,neg_one_mul,pow_one, Nat.cast_ofNat,Pi.pow_apply,Pi.neg_apply,Nat.reduceSub]
   rw [←origin_regular]
   unfold rho at H
   linear_combination (regular n x)*H

theorem actual_electric_integral(n:ℕ):
 (∫ x in (0:ℝ)..1,energyDensity n x)=
 ((n:ℝ)+1)^2/(2*(2*(n:ℝ)+3)):=by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive_derivative n t)
   (by unfold energyDensity;exact ((regular_continuous n).pow 2 |>.div_const 2).intervalIntegrable _ _)]
 unfold primitive auxiliary
 simp only [sub_self,zero_pow (by omega: n+1≠0),zero_pow (by omega: 2*n+2≠0),
  zero_pow (by omega: 2*n+3≠0),regular_one,one_pow,neg_mul,mul_zero,zero_div,neg_zero,zero_sub,
  sub_zero,mul_one,neg_one_mul]
 norm_num
 field_simp [show (n:ℝ)+1≠0 by positivity,show 2*(n:ℝ)+2≠0 by positivity,
  show 2*(n:ℝ)+3≠0 by positivity]
 ring

#print axioms primitive_derivative
#print axioms actual_electric_integral
end AdS5CFT4.Protected.GlobalCoulomb
