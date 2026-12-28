import AdS5CFT4.Protected.NeutralTwistActualGauss
/-! Genuine derivative of each nonzero collinear family
coefficient with respect to the *mother* long weight h. This
includes the extra normalization variation that would be lost
by identifying an ordinary conformal descendant ratio with
the charged scalar primary ratio alone. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist

lemma log_mul_at{f g:ℝ→ℝ}{h a b:ℝ}
 (F:HasDerivAt f (f h*a) h)(G:HasDerivAt g (g h*b) h):
 HasDerivAt (fun x=>f x*g x) ((f h*g h)*(a+b)) h:=by
 convert F.mul G using 1
 ring

lemma log_div_at{f g:ℝ→ℝ}{h a b:ℝ}
 (F:HasDerivAt f (f h*a) h)(G:HasDerivAt g (g h*b) h)(hg:g h≠0):
 HasDerivAt (fun x=>f x/g x) ((f h/g h)*(a-b)) h:=by
 convert F.div G hg using 1
 field_simp [hg]

lemma log_sq_at{f:ℝ→ℝ}{h a:ℝ}(F:HasDerivAt f (f h*a) h):
 HasDerivAt (fun x=>f x^2) ((f h)^2*(2*a)) h:=by
 convert log_mul_at F F using 1
 · funext x;ring
 · ring

lemma log_constant(c h:ℝ):HasDerivAt (fun _:ℝ=>c) (c*0) h:=by simpa using hasDerivAt_const h c
lemma log_affine(h a b:ℝ)(hn:a*h+b≠0):
 HasDerivAt (fun x:ℝ=>a*x+b) ((a*h+b)*(a/(a*h+b))) h:=by
 have H:=(((hasDerivAt_id' h).const_mul a).add_const b)
 convert H using 1
 field_simp [hn]

def middleLog(h:ℝ):ℝ:=1/(h+1)+1/(h+2)-2/(2*h+1)-2/(2*h+5)
def topLog(h:ℝ):ℝ:=2/(h+2)+2/(h+3)-2/(2*h+3)-4/(2*h+5)-2/(2*h+7)
def adjointLog(h:ℝ):ℝ:=2/(h+2)-2/(2*h+3)-2/(2*h+5)

theorem actual_middle_derivative(h:ℝ)(hh:0<h):
 HasDerivAt singletMiddle (singletMiddle h*middleLog h) h:=by
 have A:=log_affine h 1 1 (by positivity : (1*h+1:ℝ)≠0)
 have B:=log_affine h 1 2 (by positivity : (1*h+2:ℝ)≠0)
 have C:=log_affine h 2 1 (by positivity : (2*h+1:ℝ)≠0)
 have D:=log_affine h 2 5 (by positivity : (2*h+5:ℝ)≠0)
 have E:=log_div_at (log_mul_at A B) (log_mul_at (log_mul_at (log_constant 6 h) C) D)
   (by dsimp;positivity)
 convert E using 1
 · funext x;unfold singletMiddle;ring
 · unfold singletMiddle middleLog
   simp only [one_mul,zero_add]
   ring

theorem actual_top_derivative(h:ℝ)(hh:0<h):
 HasDerivAt singletTop (singletTop h*topLog h) h:=by
 have A:=log_sq_at (log_affine h 1 2 (by positivity : (1*h+2:ℝ)≠0))
 have B:=log_sq_at (log_affine h 1 3 (by positivity : (1*h+3:ℝ)≠0))
 have C:=log_affine h 2 3 (by positivity : (2*h+3:ℝ)≠0)
 have D:=log_sq_at (log_affine h 2 5 (by positivity : (2*h+5:ℝ)≠0))
 have E:=log_affine h 2 7 (by positivity : (2*h+7:ℝ)≠0)
 have F:=log_div_at (log_mul_at A B)
   (log_mul_at (log_mul_at (log_mul_at (log_constant 16 h) C) D) E)
   (by dsimp;positivity)
 convert F using 1
 · funext x;unfold singletTop;ring
 · unfold singletTop topLog
   simp only [one_mul,zero_add]
   ring

theorem actual_adjoint_top_derivative(h:ℝ)(hh:0<h):
 HasDerivAt adjointTop (adjointTop h*adjointLog h) h:=by
 have A:=log_sq_at (log_affine h 1 2 (by positivity : (1*h+2:ℝ)≠0))
 have B:=log_affine h 2 3 (by positivity : (2*h+3:ℝ)≠0)
 have C:=log_affine h 2 5 (by positivity : (2*h+5:ℝ)≠0)
 have E:=log_div_at A (log_mul_at (log_mul_at (log_constant 4 h) B) C) (by dsimp;positivity)
 convert E using 1
 · funext x;unfold adjointTop aCoeff;ring
 · unfold adjointTop aCoeff adjointLog
   simp only [one_mul,zero_add]
   ring

#print axioms actual_middle_derivative
#print axioms actual_top_derivative
#print axioms actual_adjoint_top_derivative
end AdS5CFT4.Protected.NeutralTwist
