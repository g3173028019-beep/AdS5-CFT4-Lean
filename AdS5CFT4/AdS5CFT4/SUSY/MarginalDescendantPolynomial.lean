import AdS5CFT4.SUSY.MarginalDescendantIterate
/-! The polynomial radial powers use actual derivatives at the
origin, where the nonzero-distance rpow chart cannot be used.
In d=4, ∂²(|x|²)^(n+1)=4(n+1)(n+2)(|x|²)^n globally. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real Finset Filter
open scoped Topology BigOperators

def radPow(n:ℕ)(x:Point):ℝ:=(dotSq x)^n
lemma quad_is_dotSq(x:Point):quad 0 1 0 x=dotSq x:=by simp [quad,dotSq]
lemma actual_dotSq_deriv(x:Point)(i:Fin 4):
 HasDerivAt (fun t:ℝ=>dotSq (Function.update x i t)) (2*x i) (x i):=by
 simpa [quad_is_dotSq,lin] using actual_quad_deriv 0 1 (0:Point) x i

lemma actual_radPow_first(n:ℕ)(x:Point)(i:Fin 4):
 partDeriv i (radPow (n+1)) x=2*((n:ℝ)+1)*x i*(radPow n x):=by
 have H:HasDerivAt (fun t:ℝ=>dotSq (Function.update x i t)^(n+1)) _ (x i):=
    (actual_dotSq_deriv x i).pow (n+1)
 rw [Function.update_eq_self] at H
 change deriv (fun t=>dotSq (Function.update x i t)^(n+1)) (x i)=_
 rw [H.deriv]
 simp only [radPow,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
 ring
lemma actual_radPow_second_zero(x:Point)(i:Fin 4):
 partDeriv i (partDeriv i (radPow 1)) x=2:=by
 have F:(fun t:ℝ=>partDeriv i (radPow 1) (Function.update x i t))=(fun t=>2*t):=by
   funext t
   simpa [radPow,Function.update_self] using actual_radPow_first 0 (Function.update x i t) i
 change deriv _ (x i)=_
 rw [F]
 simp
lemma actual_radPow_second_succ(n:ℕ)(x:Point)(i:Fin 4):
 partDeriv i (partDeriv i (radPow (n+2))) x=
 2*((n:ℝ)+2)*radPow (n+1) x+
 4*((n:ℝ)+2)*((n:ℝ)+1)*(x i)^2*radPow n x:=by
 have F:(fun t:ℝ=>partDeriv i (radPow (n+2)) (Function.update x i t))=
     (fun t:ℝ=>2*((n:ℝ)+2)*t*dotSq (Function.update x i t)^(n+1)):=by
   funext t
   calc _=2*(((n+1:ℕ):ℝ)+1)*(Function.update x i t i)*radPow (n+1) (Function.update x i t):=
        actual_radPow_first (n+1) (Function.update x i t) i
        _=_:=by rw [Function.update_self];unfold radPow;push_cast;ring
 have H:=(((hasDerivAt_id' (x i)).const_mul (2*((n:ℝ)+2))).mul ((actual_dotSq_deriv x i).pow (n+1)))
 rw [Function.update_eq_self] at H
 change deriv _ (x i)=_
 rw [F]
 have J:HasDerivAt (fun t:ℝ=>2*((n:ℝ)+2)*t*dotSq (Function.update x i t)^(n+1)) _ (x i):=H
 rw [J.deriv]
 simp only [Pi.pow_apply,Function.update_eq_self]
 simp only [radPow,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
 ring
theorem actual_laplace_radPow(n:ℕ)(x:Point):
 laplace (radPow (n+1)) x=4*((n:ℝ)+1)*((n:ℝ)+2)*radPow n x:=by
 cases n with
 | zero=>
   change (∑i:Fin 4,partDeriv i (partDeriv i (radPow 1)) x)=_
   simp_rw [actual_radPow_second_zero]
   norm_num [radPow]
 | succ n=>
   unfold laplace
   simp_rw [show n+1+1=n+2 by omega,actual_radPow_second_succ]
   rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum]
   norm_num [radPow]
   rw [show (∑i:Fin 4,x i^2)=dotSq x by rfl,pow_succ]
   ring
lemma lapIter_succ_alt(n:ℕ)(f:Point→ℝ):lapIter (n+1) f=lapIter n (laplace f):=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   change laplace (lapIter (n+1) f)=laplace (lapIter n (laplace f))
   rw [ih]
theorem actual_poly_lapIter(n:ℕ)(x:Point):
 lapIter n (radPow n) x=4^n*(n.factorial:ℝ)*((n+1).factorial:ℝ):=by
 induction n with
 | zero=>simp [lapIter,radPow]
 | succ n ih=>
   rw [lapIter_succ_alt,show laplace (radPow (n+1))=
       (fun x=>4*((n:ℝ)+1)*((n:ℝ)+2)*radPow n x) by funext y;exact actual_laplace_radPow n y,
       actual_lapIter_const_mul]
   change 4*((n:ℝ)+1)*((n:ℝ)+2)*lapIter n (radPow n) x=_
   rw [ih,pow_succ,Nat.factorial_succ (n+1),Nat.factorial_succ n]
   push_cast;ring

#print axioms actual_laplace_radPow
#print axioms actual_poly_lapIter
end AdS5CFT4.SUSY.MarginalDescendant
