import AdS5CFT4.Protected.GlobalCoulombGauss
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoulomb
open Real MeasureTheory
open scoped Interval
def crossAux(n m:ℕ)(x:ℝ):ℝ:= -((1-x)^(n+1))/((n:ℝ)+1)+((m:ℝ)+2)*(1-x)^(n+m+2)/((n:ℝ)+m+2)-((m:ℝ)+1)*(1-x)^(n+m+3)/((n:ℝ)+m+3)
def crossPrimitive(n m:ℕ)(x:ℝ):ℝ:= -x*regular n x*regular m x+((n:ℝ)+1)*(n+2)*crossAux n m x+((m:ℝ)+1)*(m+2)*crossAux m n x
lemma crossAux_deriv(n m:ℕ)(x:ℝ):HasDerivAt (crossAux n m) ((1-x)^n*flux m x) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 have E:=(((D.pow (n+1)).neg.div_const ((n:ℝ)+1)).add (((D.pow (n+m+2)).const_mul ((m:ℝ)+2)).div_const ((n:ℝ)+m+2))).sub (((D.pow (n+m+3)).const_mul ((m:ℝ)+1)).div_const ((n:ℝ)+m+3))
 convert E using 1
 · funext t;rfl
 · simp only [flux,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.add_sub_cancel,mul_neg,neg_mul,one_mul,neg_neg]
   rw [show n+m+2-1=n+(m+1) by omega,show n+m+3-1=n+(m+2) by omega]
   rw [pow_add (1-x) n (m+1),pow_add (1-x) n (m+2),pow_succ (1-x) (m+1)]
   field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+m+2≠0 by positivity,show (n:ℝ)+m+3≠0 by positivity] <;>ring
lemma regular_differential(n:ℕ)(x:ℝ):regular n x+x*deriv (regular n) x=rho n x:=by
 have D:HasDerivAt (fun t=>t*regular n t) (regular n x+x*deriv (regular n) x) x:=by
   convert (hasDerivAt_id x).mul (regular_differentiable n x).hasDerivAt using 1 <;> first | rfl | simp
 rw [show (fun t=>t*regular n t)=flux n from funext (origin_regular n)] at D
 exact D.deriv.symm.trans (actual_flux_derivative n x).deriv
lemma crossPrimitive_deriv(n m:ℕ)(x:ℝ):HasDerivAt (crossPrimitive n m) (regular n x*regular m x) x:=by
 have E:=((((hasDerivAt_id x).neg.mul (regular_differentiable n x).hasDerivAt).mul (regular_differentiable m x).hasDerivAt).add ((crossAux_deriv n m x).const_mul (((n:ℝ)+1)*(n+2)))).add ((crossAux_deriv m n x).const_mul (((m:ℝ)+1)*(m+2)))
 convert E using 1
 · funext t;rfl
 · simp only [id_eq,neg_one_mul,Pi.neg_apply,Pi.mul_apply]
   have H:=regular_differential n x
   have J:=regular_differential m x
   unfold rho at H J
   rw [←origin_regular m,←origin_regular n]
   linear_combination regular m x*H+regular n x*J
theorem measured_cross(n m:ℕ): (∫x in (0:ℝ)..1,regular n x*regular m x)=((n:ℝ)+1)*(m+1)/((n:ℝ)+m+3):=by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>crossPrimitive_deriv n m x) (((regular_continuous n).mul (regular_continuous m)).intervalIntegrable _ _)]
 unfold crossPrimitive crossAux
 simp only [sub_self,zero_pow (by omega:n+1≠0),zero_pow (by omega:m+1≠0),zero_pow (by omega:n+m+2≠0),zero_pow (by omega:n+m+3≠0),zero_pow (by omega:m+n+2≠0),zero_pow (by omega:m+n+3≠0),regular_one,one_pow,neg_mul,mul_zero,zero_div,neg_zero,zero_sub,sub_zero,mul_one,neg_one_mul]
 norm_num
 field_simp [show (n:ℝ)+1≠0 by positivity,show (m:ℝ)+1≠0 by positivity,show (n:ℝ)+m+2≠0 by positivity,show (m:ℝ)+n+2≠0 by positivity,show (n:ℝ)+m+3≠0 by positivity,show (m:ℝ)+n+3≠0 by positivity] <;>ring
def mixedDensity(L c Q R:ℝ)(n m:ℕ)(x:ℝ):ℝ:=maxwellWeight L c x*field L c Q n x*field L c R m x
theorem actual_mixed_density{L c x:ℝ}(hL:0<L)(hc:0<c)(hx:0<x)(h1:x<1)(Q R:ℝ)(n m:ℕ):mixedDensity L c Q R n m x=(c*Q*R/(2*angularArea*L))*(regular n x*regular m x):=by
 unfold mixedDensity field
 rw [actual_weight hL hx h1,←origin_regular n,←origin_regular m]
 field_simp [hL.ne',hc.ne',hx.ne',area_pos.ne'] <;>ring
theorem physical_cross_energy{L c:ℝ}(hL:0<L)(hc:0<c)(Q R:ℝ)(n m:ℕ): (∫x in (0:ℝ)..1,mixedDensity L c Q R n m x)=(c*Q*R/(2*angularArea*L))*(((n:ℝ)+1)*(m+1)/((n:ℝ)+m+3)):=by
 rw [←measured_cross,←intervalIntegral.integral_const_mul]
 apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
 intro x hx
 exact actual_mixed_density hL hc hx.1 hx.2 Q R n m
#print axioms measured_cross
#print axioms physical_cross_energy
end AdS5CFT4.Protected.GlobalCoulomb
