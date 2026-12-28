import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoOrbit
open Real
abbrev V:=Fin 4→ℝ
def path(a s t:ℝ):V:=![cosh a*cos t,cosh a*sin t,s*sinh a*cos t,s*sinh a*sin t]
def vel(a s t:ℝ):V:=![-cosh a*sin t,cosh a*cos t,-s*sinh a*sin t,s*sinh a*cos t]
def eta(x:V):ℝ:= -(x 0)^2-(x 1)^2+(x 2)^2+(x 3)^2
theorem actual_norm(a s t:ℝ)(hs:s^2=1):eta (path a s t)= -1:=by
 calc
   _ = (sinh a^2-cosh a^2)*(sin t^2+cos t^2) := by
     simp only [eta,path,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,mul_pow,hs,one_mul]
     ring
   _ = _ := by rw [sin_sq_add_cos_sq];linarith [cosh_sq_sub_sinh_sq a]
theorem actual_velocity(a s t:ℝ)(i:Fin 4):HasDerivAt (fun u=>path a s u i) (vel a s t i) t:=by
 fin_cases i <;> first | simpa [path,vel,mul_neg] using (hasDerivAt_cos t).const_mul (cosh a) | simpa [path,vel] using (hasDerivAt_sin t).const_mul (cosh a) | simpa [path,vel,mul_neg,neg_mul] using (hasDerivAt_cos t).const_mul (s*sinh a) | simpa [path,vel] using (hasDerivAt_sin t).const_mul (s*sinh a)
theorem actual_acceleration(a s t:ℝ)(i:Fin 4):HasDerivAt (fun u=>vel a s u i) (-(path a s t i)) t:=by
 fin_cases i <;> first | simpa [path,vel,neg_mul] using (hasDerivAt_sin t).const_mul (-cosh a) | simpa [path,vel,mul_neg,neg_mul] using (hasDerivAt_cos t).const_mul (cosh a) | simpa [path,vel,neg_mul] using (hasDerivAt_sin t).const_mul (-s*sinh a) | simpa [path,vel,mul_neg,neg_mul] using (hasDerivAt_cos t).const_mul (s*sinh a)
def E(m:ℝ)(x v:V):ℝ:=m*(x 0*v 1-x 1*v 0)
def J(m:ℝ)(x v:V):ℝ:=m*(x 2*v 3-x 3*v 2)
def mixed(m:ℝ)(x v:V):ℝ:=m*(x 0*v 3-x 3*v 0)
theorem actual_charges(m a s t:ℝ)(hs:s^2=1):
 E m (path a s t) (vel a s t)=m*cosh a^2 ∧ J m (path a s t) (vel a s t)=m*sinh a^2 ∧ mixed m (path a s t) (vel a s t)=s*m*cosh a*sinh a:=by
 simp only [E,J,mixed,path,vel,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
 constructor
 · linear_combination m*cosh a^2*(sin_sq_add_cos_sq t)
 constructor
 · linear_combination m*s^2*sinh a^2*(sin_sq_add_cos_sq t)+m*sinh a^2*hs
 · linear_combination s*m*cosh a*sinh a*(sin_sq_add_cos_sq t)
def boost(a:ℝ)(x:V):V:=![cosh a*x 0-sinh a*x 2,cosh a*x 1-sinh a*x 3,cosh a*x 2-sinh a*x 0,cosh a*x 3-sinh a*x 1]
theorem boost_metric(a:ℝ)(x:V):eta (boost a x)=eta x:=by
 calc
   _ = (cosh a^2-sinh a^2)*eta x := by simp only [boost,eta,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons];ring
   _ = _ := by rw [cosh_sq_sub_sinh_sq,one_mul]
theorem helical_invariant(a m:ℝ)(x v:V):E m (boost a x) (boost a v)-J m (boost a x) (boost a v)=E m x v-J m x v:=by
 calc
   _ = (cosh a^2-sinh a^2)*(E m x v-J m x v) := by simp only [E,J,boost,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons];ring
   _ = _ := by rw [cosh_sq_sub_sinh_sq,one_mul]
theorem boost_first(a t:ℝ):boost a (path a 1 t)=path 0 1 t:=by
 ext i;fin_cases i <;> simp [boost,path] <;> nlinarith only [congrArg (fun z:ℝ=>z*cos t) (cosh_sq_sub_sinh_sq a),congrArg (fun z:ℝ=>z*sin t) (cosh_sq_sub_sinh_sq a)]
theorem boost_other(a b t:ℝ):boost a (path b (-1) t)=path (a+b) (-1) t:=by
 ext i;fin_cases i <;>simp [boost,path,cosh_add,sinh_add] <;>ring
def spin(m n a b:ℝ):ℝ:=m*sinh a^2+n*sinh b^2
theorem com_from_noether(m n a b t:ℝ)
 (H:mixed m (path a 1 t) (vel a 1 t)+mixed n (path b (-1) t) (vel b (-1) t)=0):
 m*sinh (2*a)=n*sinh (2*b):=by
 rw [(actual_charges m a 1 t (by norm_num)).2.2,(actual_charges n b (-1) t (by norm_num)).2.2] at H
 rw [sinh_two_mul,sinh_two_mul];linear_combination 2*H
theorem relative_radius{m n:ℝ}(hm:0<m)(hn:0<n)(a b:ℝ)(com:m*sinh (2*a)=n*sinh (2*b)):
 sinh (a+b)^2=spin m n a b*(spin m n a b+m+n)/(m*n):=by
 have S:m*cosh (2*a)+n*cosh (2*b)=m+n+2*spin m n a b:=by
  rw [cosh_two_mul,cosh_two_mul];unfold spin
  linear_combination m*(cosh_sq_sub_sinh_sq a)+n*(cosh_sq_sub_sinh_sq b)
 have T:(m*cosh (2*a)+n*cosh (2*b))^2-(m*sinh (2*a)-n*sinh (2*b))^2=
    m^2+n^2+2*m*n*cosh (2*(a+b)):=by
  rw [show 2*(a+b)=2*a+2*b by ring,cosh_add]
  linear_combination m^2*(cosh_sq_sub_sinh_sq (2*a))+n^2*(cosh_sq_sub_sinh_sq (2*b))
 rw [S,com,sub_self,zero_pow (by decide:2≠0),sub_zero,cosh_two_mul] at T
 rw [show cosh (a+b)^2=sinh (a+b)^2+1 by linarith [cosh_sq_sub_sinh_sq (a+b)]] at T
 apply (eq_div_iff (mul_pos hm hn).ne').2
 linear_combination -T/4
#print axioms actual_velocity
#print axioms actual_acceleration
#print axioms helical_invariant
#print axioms com_from_noether
#print axioms relative_radius
end AdS5CFT4.Protected.GlobalCoOrbit
