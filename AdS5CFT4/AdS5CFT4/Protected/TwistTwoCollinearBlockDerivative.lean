import AdS5CFT4.SUSY.PositiveGaussKernels
/-! Genuine derivative of each collinear Gauss coefficient in its
weight parameter. The perturbation of h at the twist-two wall
includes this finite contribution as well as the leading log. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset
open AdS5CFT4.SUSY.PositiveBlock (step coeff)

def stepLog (h:ℝ)(n:ℕ):ℝ:=2*(1/(h+n)-1/(2*h+n))
def coeffLog(h:ℝ)(n:ℕ):ℝ:=∑i∈range n,stepLog h i

lemma step_derivative {h:ℝ}(hh:0<h)(n:ℕ):
 HasDerivAt (fun x=>step x n) (step h n*stepLog h n) h:=by
 have H:0<h+n:=by positivity
 have J:0<2*h+n:=by positivity
 have K:0<(n:ℝ)+1:=by positivity
 have A:HasDerivAt (fun x:ℝ=>x+n) 1 h:=by simpa using (hasDerivAt_id h).add_const (n:ℝ)
 have B:HasDerivAt (fun x:ℝ=>2*x+n) 2 h:=by simpa using ((hasDerivAt_id h).const_mul 2).add_const (n:ℝ)
 have E:HasDerivAt (fun x:ℝ=>(x+n)^2/(((n:ℝ)+1)*(2*x+n)))
   _ h:=(A.pow 2).div (B.const_mul ((n:ℝ)+1)) (mul_ne_zero K.ne' J.ne')
 convert E using 1
 · rfl
 · unfold step stepLog
   simp only [Pi.pow_apply]
   field_simp [H.ne',J.ne',K.ne']
   ring

theorem actual_gauss_coeff_derivative {h:ℝ}(hh:0<h)(n:ℕ):
 HasDerivAt (fun x=>coeff x n) (coeff h n*coeffLog h n) h:=by
 induction n with
 | zero=>simpa [coeff,coeffLog] using (hasDerivAt_const h (1:ℝ))
 | succ n ih=>
   have E:HasDerivAt (fun x=>step x n*coeff x n)
     (step h n*stepLog h n*coeff h n+step h n*(coeff h n*coeffLog h n)) h:=(step_derivative hh n).mul ih
   rw [show coeff h (Nat.succ n)=step h n*coeff h n by rfl]
   unfold coeffLog
   rw [sum_range_succ]
   change HasDerivAt (fun x=>step x n*coeff x n) _ h
   convert E using 1
   unfold coeffLog
   ring

def weightDerivative(h c:ℝ)(n:ℕ):ℝ:=c*coeff h n*coeffLog h n

theorem actual_weight_perturbation {h:ℝ}(hh:0<h)(c:ℝ)(n:ℕ):
 HasDerivAt (fun a=>coeff (h+c*a) n) (weightDerivative h c n) 0:=by
 have A:HasDerivAt (fun a:ℝ=>h+c*a) c 0:=by simpa using ((hasDerivAt_id (0:ℝ)).const_mul c).const_add h
 have E0 := actual_gauss_coeff_derivative hh n
 have P:(fun a:ℝ=>h+c*a) 0=h:=by simp
 have E1:HasDerivAt (fun x=>coeff x n) (coeff h n*coeffLog h n) ((fun a:ℝ=>h+c*a) 0):=P.symm ▸ E0
 have E:=E1.comp (0:ℝ) A
 change HasDerivAt (fun a:ℝ=>coeff (h+c*a) n) _ 0 at E
 rw [show coeff h n*coeffLog h n*c=weightDerivative h c n by unfold weightDerivative;ring] at E
 exact E

#print axioms actual_gauss_coeff_derivative
#print axioms actual_weight_perturbation
end AdS5CFT4.Protected.HighSpin.FiniteOPE
