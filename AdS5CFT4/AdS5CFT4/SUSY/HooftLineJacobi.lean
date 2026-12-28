import AdS4CFT3.GlobalSpectrum
import AdS5CFT4.SUSY.HooftLineSphereChart
/-! The actual regular Jacobi polynomial for the charged angular
monopole equation in the sphere chart u=(1−cosθ)/2.
Reuse the independently verified generic terminating Gauss recurrence
from GlobalSpectrum (no AdS4 physical radial masses). -/
noncomputable section
open Polynomial
open scoped Polynomial BigOperators
namespace AdS5CFT4.SUSY.HooftLine
open AdS4CFT3.GlobalSpectrum (coeff coeff_zero coeff_succ coeff_tail_zero coefficient_equation
 coefficient_nonzero truncPoly truncPoly_coeff hyperOp hyperOp_zero_iff)
def a(m:ℤ):ℕ:=m.natAbs
def b(p m:ℤ):ℕ:=(m-p).natAbs
def shell(a b:ℕ)(n:ℕ):ℝ:=((a:ℝ)+b)/2+n
def jacobi(a b n:ℕ):ℝ[X]:=truncPoly (-(n:ℝ)) ((a:ℝ)+b+n+1) ((a:ℝ)+1) n
theorem actual_coeff(a b n j:ℕ):
 (jacobi a b n).coeff j=coeff (-(n:ℝ)) ((a:ℝ)+b+n+1) ((a:ℝ)+1) j:=by
 rw [jacobi,truncPoly_coeff]
 split_ifs with h
 · rfl
 · have hz:coeff (-(n:ℝ)) ((a:ℝ)+b+n+1) ((a:ℝ)+1) (n+1)=0:=by simp [coeff_succ]
   have h':n+1≤j:=by omega
   rw [←Nat.add_sub_of_le h',coeff_tail_zero _ _ _ hz]
lemma actual_normalization(a b n:ℕ):(jacobi a b n).eval 0=1:=by
 rw [←Polynomial.coeff_zero_eq_eval_zero,actual_coeff,coeff_zero]
theorem exact_degree(a b n:ℕ):
 (jacobi a b n).coeff n≠0∧∀j>n,(jacobi a b n).coeff j=0:=by
 constructor
 · rw [actual_coeff]
   apply coefficient_nonzero (by positivity) n
   · intro j h
     have hj:(j:ℝ)<n:=by exact_mod_cast h
     linarith
   · intro j h;positivity
 · intro j h
   rw [jacobi,truncPoly_coeff,if_neg (not_le.mpr h)]
theorem actual_jacobi_ODE(a b n:ℕ):
 hyperOp (-(n:ℝ)) ((a:ℝ)+b+n+1) ((a:ℝ)+1) (jacobi a b n)=0:=by
 rw [hyperOp_zero_iff]
 intro j
 rw [actual_coeff,actual_coeff]
 exact coefficient_equation _ _ _ (by positivity) _
theorem actual_jacobi_eval(a b n:ℕ)(u:ℝ):
 w u*(jacobi a b n).derivative.derivative.eval u+
 ((a:ℝ)+1-((a:ℝ)+b+2)*u)*(jacobi a b n).derivative.eval u+
 (n:ℝ)*((a:ℝ)+b+n+1)*(jacobi a b n).eval u=0:=by
 have H:=congrArg (eval u) (actual_jacobi_ODE a b n)
 unfold hyperOp at H
 simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_zero] at H
 unfold w
 linear_combination H
#print axioms actual_normalization
#print axioms exact_degree
#print axioms actual_jacobi_eval
end AdS5CFT4.SUSY.HooftLine
