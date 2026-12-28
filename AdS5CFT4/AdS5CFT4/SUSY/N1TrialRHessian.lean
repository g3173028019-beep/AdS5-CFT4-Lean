import AdS5CFT4.SUSY.N1TrialRMax
/-! Actual trial R flavour anomaly and curvature for a general
Cartan direction (u,v,−u−v), including finite colour rank.
The physical current-correlator Ward relation τ_FF=−3TrRF²
at a superconformal point is external; the literal matrix trace
and actual Hessian evaluation are independent here. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.N1Trial
def flavour(u v:ℝ)(i:Fin 4):ℝ:=![0,u,v,-u-v] i
def flavourMatrix(d:ℕ)(u v:ℝ):Matrix (Fin d×Fin 4) (Fin d×Fin 4) ℝ:=
 Matrix.diagonal (fun i=>flavour u v i.2)
def qform(u v:ℝ):ℝ:=u^2+u*v+v^2
def trialLine(d:ℕ)(u v t:ℝ):ℝ:=trialA d (2/3+u*t) (2/3+v*t)
def traceRF2(d:ℕ)(u v:ℝ):ℝ:=
 ((trialMatrix d (2/3) (2/3))*((flavourMatrix d u v)^2)).trace
theorem actual_mixed_trace(d:ℕ)(u v:ℝ):traceRF2 d u v=-(2/3:ℝ)*(d:ℝ)*qform u v:=by
 simp [traceRF2,trialMatrix,flavourMatrix,Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,
   Matrix.trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_four,charge,flavour,qform]
 ring
theorem actual_line_poly(d:ℕ)(u v t:ℝ):
 trialLine d u v t=fac d*((2/3)^3-(2/3)*qform u v*t^2-u*v*(u+v)*t^3):=by
 rw [trialLine,actual_trial_poly]
 unfold fac qform
 ring
def lineD(d:ℕ)(u v t:ℝ):ℝ:=fac d*(-(4/3)*qform u v*t-3*u*v*(u+v)*t^2)
theorem actual_line_derivative(d:ℕ)(u v t:ℝ):
 HasDerivAt (trialLine d u v) (lineD d u v t) t:=by
 have c:HasDerivAt (fun s:ℝ=>(2/3:ℝ)^3) 0 t:=hasDerivAt_const _ _
 have a:=((hasDerivAt_id' t).pow 2).const_mul ((2/3)*qform u v)
 have b:=((hasDerivAt_id' t).pow 3).const_mul (u*v*(u+v))
 have E:=((c.sub a).sub b).const_mul (fac d)
 convert E using 1
 · funext s
   simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply]
   rw [actual_line_poly]
 · unfold lineD
   congr 1
   norm_num <;> ring
theorem actual_line_second(d:ℕ)(u v t:ℝ):
 HasDerivAt (lineD d u v) (fac d*(-(4/3)*qform u v-6*u*v*(u+v)*t)) t:=by
 have a:HasDerivAt (fun s=>-(4/3)*qform u v*s) (-(4/3)*qform u v) t:=by
  simpa using (hasDerivAt_id' t).const_mul (-(4/3)*qform u v)
 have b:=((hasDerivAt_id' t).pow 2).const_mul (3*u*v*(u+v))
 have E:=(a.sub b).const_mul (fac d)
 convert E using 1
 · funext s
   rfl
 · congr 1
   norm_num <;> ring
lemma qform_pos(u v:ℝ)(h:u≠0∨v≠0):0<qform u v:=by
 have eq:qform u v=(u^2+v^2+(u+v)^2)/2:=by unfold qform;ring
 rw [eq]
 rcases h with h|h
 · have :0<u^2:=sq_pos_of_ne_zero h
   positivity
 · have :0<v^2:=sq_pos_of_ne_zero h
   positivity
theorem actual_hessian_anomaly{d:ℕ}(hd:0<d)(u v:ℝ)(h:u≠0∨v≠0):
 deriv (deriv (trialLine d u v)) 0=(27/16:ℝ)*traceRF2 d u v ∧
 deriv (deriv (trialLine d u v)) 0<0:=by
 have E:deriv (trialLine d u v)=lineD d u v:=funext fun t=>(actual_line_derivative d u v t).deriv
 rw [E,(actual_line_second d u v 0).deriv,actual_mixed_trace]
 constructor
 · unfold fac;ring
 · have H:=qform_pos u v h
   have F:=fac_pos hd
   simp only [mul_zero,sub_zero]
   apply mul_neg_of_pos_of_neg F
   linarith
#print axioms actual_mixed_trace
#print axioms actual_hessian_anomaly
end AdS5CFT4.SUSY.Singleton.N1Trial
