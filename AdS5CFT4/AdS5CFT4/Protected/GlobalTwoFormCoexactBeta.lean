import AdS5CFT4.Protected.GlobalTwoFormCoexactEndpoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual radial spatial-wedge normalization of the selected
higher-angular mode. A true polynomial/trigonometric FTC
recurrence evaluates the integral at all positive degrees. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.Coexact
open Real MeasureTheory Set
open scoped Interval

def wd(n m:ℕ)(r:ℝ):ℝ:=2*Real.sin r^(2*n+1)*Real.cos r^(2*m+1)
def mass(n m:ℕ):ℝ:=∫r in (0:ℝ)..(Real.pi/2),wd n m r

lemma wd_cont(n m:ℕ):Continuous (wd n m):=by unfold wd;fun_prop
lemma wd_int(n m:ℕ):IntervalIntegrable (wd n m) volume 0 (Real.pi/2):=
 (wd_cont n m).intervalIntegrable _ _

lemma base_primitive(m:ℕ)(r:ℝ):
 HasDerivAt (fun r=> -Real.cos r^(2*m+2)/((m:ℝ)+1)) (wd 0 m r) r:=by
 have J:=(((Real.hasDerivAt_cos r).pow (2*m+2)).neg.div_const ((m:ℝ)+1))
 convert J using 1
 unfold wd
 rw [show 2*m+2-1=2*m+1 by omega]
 push_cast
 field_simp [show (m:ℝ)+1≠0 by positivity] <;>ring

lemma base_mass(m:ℕ):mass 0 m=1/((m:ℝ)+1):=by
 unfold mass
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>base_primitive m x) (wd_int 0 m)]
 rw [Real.cos_pi_div_two,Real.cos_zero]
 simp [div_eq_mul_inv]

lemma rec_primitive(n m:ℕ)(r:ℝ):
 HasDerivAt (fun r=>Real.sin r^(2*n+2)*Real.cos r^(2*m+2))
 (((n:ℝ)+1)*wd n (m+1) r-((m:ℝ)+1)*wd (n+1) m r) r:=by
 have J:=((Real.hasDerivAt_sin r).pow (2*n+2)).mul ((Real.hasDerivAt_cos r).pow (2*m+2))
 convert J using 1
 unfold wd
 rw [show 2*n+2-1=2*n+1 by omega,show 2*m+2-1=2*m+1 by omega,
  show 2*(m+1)+1=(2*m+2)+1 by omega,show 2*(n+1)+1=(2*n+2)+1 by omega]
 simp only [pow_succ,Pi.mul_apply,Pi.pow_apply]
 push_cast;ring

lemma mass_recurrence(n m:ℕ):((m:ℝ)+1)*mass (n+1) m=((n:ℝ)+1)*mass n (m+1):=by
 have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun r=>Real.sin r^(2*n+2)*Real.cos r^(2*m+2))
    (fun r (_:r∈uIcc (0:ℝ) (Real.pi/2))=>rec_primitive n m r)
    (((wd_int n (m+1)).const_mul _).sub ((wd_int (n+1) m).const_mul _))
 rw [intervalIntegral.integral_sub ( (wd_int n (m+1)).const_mul _) ((wd_int (n+1) m).const_mul _),
     intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at J
 simp [Real.sin_zero,Real.cos_zero,Real.sin_pi_div_two,Real.cos_pi_div_two,
  show 2*n+2≠0 by omega,show 2*m+2≠0 by omega] at J
 unfold mass
 linarith

theorem exact_mass(n m:ℕ):mass n m=(n.factorial:ℝ)*(m.factorial:ℝ)/((n+m+1).factorial:ℝ):=by
 induction n generalizing m with
 | zero=>
   rw [base_mass]
   simp only [zero_add,Nat.factorial_zero,Nat.cast_one,one_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
   field_simp [show (m:ℝ)+1≠0 by positivity,show (m.factorial:ℝ)≠0 by positivity] <;>norm_num
 | succ n ih=>
   have R:=mass_recurrence n m
   have M:(m:ℝ)+1≠0:=by positivity
   have E:mass (n+1) m=((n:ℝ)+1)*mass n (m+1)/((m:ℝ)+1):=by
     apply (eq_div_iff M).mpr
     rw [mul_comm];exact R
   rw [E,ih,Nat.factorial_succ n,Nat.factorial_succ m,
       show n+(m+1)+1=n+1+m+1 by omega]
   push_cast
   field_simp [M,show (((n+1+m+1).factorial):ℝ)≠0 by positivity] <;>ring

#print axioms exact_mass
end AdS5CFT4.Protected.GlobalTwoForm.Coexact
