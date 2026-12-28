import AdS5CFT4.SUSY.MarginalDescendantPower
/-! The actual repeated Laplacian on the positive separated
quadratic chart, by local equality under the two derivatives.
This proves the physical all-level P² descendant source rather
than assigning its raising coefficients by hand. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real Finset Filter
open scoped Topology BigOperators

def rise(a:ℝ):ℕ→ℝ
 | 0=>1
 | n+1=>rise a n*(a+n)
lemma rise_pos{a:ℝ}(ha:0<a)(n:ℕ):0<rise a n:=by
 induction n with
 | zero=>simp [rise]
 | succ n ih=>exact mul_pos ih (by positivity)
lemma rise_succ(a:ℝ)(n:ℕ):rise a (n+1)=rise a n*(a+n):=rfl

lemma partial_local_eq{A s:ℝ}{b x:Point}(i:Fin 4){f g:Point→ℝ}
    (H:∀y,0<quad A s b y→f y=g y)(P:0<quad A s b x):
 partDeriv i f x=partDeriv i g x:=by
 unfold partDeriv
 apply Filter.EventuallyEq.deriv_eq
 filter_upwards [actual_quad_update_pos i P] with t ht
 exact H _ ht

lemma laplace_local_eq{A s:ℝ}{b x:Point}{f g:Point→ℝ}
    (H:∀y,0<quad A s b y→f y=g y)(P:0<quad A s b x):
 laplace f x=laplace g x:=by
 unfold laplace
 apply sum_congr rfl;intro i _
 apply partial_local_eq i (A:=A) (s:=s) (b:=b) (x:=x) _ P
 intro y hy
 exact partial_local_eq i H hy

lemma partDeriv_const_mul(k:ℝ)(i:Fin 4)(f:Point→ℝ)(x:Point):
 partDeriv i (fun y=>k*f y) x=k*partDeriv i f x:=by
 unfold partDeriv
 exact deriv_const_mul_field k
lemma laplace_const_mul(k:ℝ)(f:Point→ℝ)(x:Point):
 laplace (fun y=>k*f y) x=k*laplace f x:=by
 unfold laplace
 rw [mul_sum]
 apply sum_congr rfl;intro i _
 have E:partDeriv i (fun y=>k*f y)=(fun y=>k*partDeriv i f y):=funext (partDeriv_const_mul k i f)
 rw [E,partDeriv_const_mul]

def lapCoeff(s a:ℝ)(n:ℕ):ℝ:=(4*s)^n*rise a n*rise (a-1) n

theorem actual_lapIter_kernel{A s a:ℝ}{b:Point}(rel:dotSq b=s*A)(n:ℕ):
 ∀x,0<quad A s b x→lapIter n (kernel A s b a) x=
     lapCoeff s a n*kernel A s b (a+n) x:=by
 induction n with
 | zero=>
   intro x hx
   simp [lapIter,lapCoeff,rise]
 | succ n ih=>
   intro x hx
   rw [lapIter,laplace_local_eq ih hx,laplace_const_mul,actual_laplace_kernel hx rel]
   unfold lapCoeff
   rw [rise_succ,rise_succ,pow_succ]
   push_cast
   rw [show a+n+1=a+(n+1) by ring]
   ring
theorem actual_lapIter_const_mul(k:ℝ)(f:Point→ℝ)(n:ℕ):
 lapIter n (fun y=>k*f y)=(fun y=>k*lapIter n f y):=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   funext x;rw [lapIter,lapIter,ih,laplace_const_mul]
#print axioms actual_lapIter_kernel
#print axioms actual_lapIter_const_mul
end AdS5CFT4.SUSY.MarginalDescendant
