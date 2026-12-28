import AdS5CFT4.SUSY.RChannelRodrigues
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Real interval polynomial integrals: all boundary terms
vanish in the repeated Rodrigues integration by parts.
This proves orthogonality without assuming a positive
radial measure or a spectral theorem for the CFT. -/
noncomputable section
open Polynomial MeasureTheory Set
open scoped Interval
namespace AdS5CFT4.SUSY.RChannel

def moment(p:ℝ[X]):ℝ:=∫x in (0:ℝ)..1,p.eval x
def gram(p q:ℝ[X]):ℝ:=moment (p*q)
lemma moment_zero:moment 0=0:=by simp [moment]
lemma moment_const(c:ℝ)(p:ℝ[X]):moment (C c*p)=c*moment p:=by
 simp [moment,intervalIntegral.integral_const_mul]
lemma gram_constR(p q:ℝ[X])(c:ℝ):gram p (C c*q)=c*gram p q:=by
 unfold gram
 rw [show p*(C c*q)=C c*(p*q) by ring,moment_const]
lemma gram_constL(p q:ℝ[X])(c:ℝ):gram (C c*p) q=c*gram p q:=by
 simp only [gram,mul_assoc,moment_const]
lemma gram_zeroR(p:ℝ[X]):gram p 0=0:=by simp [gram,moment_zero]
lemma gram_zeroL(p:ℝ[X]):gram 0 p=0:=by simp [gram,moment_zero]
lemma gram_sym(p q:ℝ[X]):gram p q=gram q p:=by simp [gram,mul_comm]

lemma parts(p q:ℝ[X]):
 gram p (derivative q)=p.eval 1*q.eval 1-p.eval 0*q.eval 0-gram (derivative p) q:=by
 unfold gram moment
 simp only [eval_mul]
 exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
  (fun x _=>p.hasDerivAt x) (fun x _=>q.hasDerivAt x)
  (p.derivative.continuous.intervalIntegrable _ _)
  (q.derivative.continuous.intervalIntegrable _ _)

lemma rod_zero(n j:ℕ)(h:j<n):
 (derivative^[j] (rod n)).eval 0=0:=by
 have d:(X:ℝ[X])^n∣rod n:=dvd_mul_right _ _
 obtain ⟨q,E⟩:=pow_sub_dvd_iterate_derivative_of_pow_dvd j d
 rw [E,eval_mul,eval_pow,eval_X,zero_pow (by omega : n-j≠0),zero_mul]
lemma rod_one(n j:ℕ)(h:j<n):
 (derivative^[j] (rod n)).eval 1=0:=by
 have d:(1-(X:ℝ[X]))^n∣rod n:=dvd_mul_left _ _
 obtain ⟨q,E⟩:=pow_sub_dvd_iterate_derivative_of_pow_dvd j d
 rw [E,eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,zero_pow (by omega : n-j≠0),zero_mul]

theorem repeated_parts(n j:ℕ)(h:j≤n)(p:ℝ[X]):
 gram p (derivative^[j] (rod n))=(-1:ℝ)^j*gram (derivative^[j] p) (rod n):=by
 induction j generalizing p with
 | zero=>simp
 | succ j IH=>
   rw [Function.iterate_succ_apply',parts,rod_zero n j (by omega),rod_one n j (by omega),
    mul_zero,mul_zero,sub_self,zero_sub,IH (by omega)]
   rw [Function.iterate_succ_apply,pow_succ];ring

/-- Every polynomial of degree less than n is orthogonal to
the exact n-th shifted Legendre polynomial. -/
theorem orthogonal_degree(n:ℕ)(p:ℝ[X])(h:p.natDegree<n):
 gram p (realLeg n)=0:=by
 have E:=repeated_parts n n le_rfl p
 rw [rodrigues,gram_constR,iterate_derivative_eq_zero h,gram_zeroL,mul_zero] at E
 exact (mul_eq_zero.mp E).resolve_left (by positivity)
theorem leg_orthogonal(n m:ℕ)(h:n≠m):
 gram (realLeg n) (realLeg m)=0:=by
 rcases lt_or_gt_of_ne h with H|H
 · exact orthogonal_degree m _ (by rw [real_degree];exact H)
 · rw [gram_sym];exact orthogonal_degree n _ (by rw [real_degree];exact H)

#print axioms repeated_parts
#print axioms leg_orthogonal
end AdS5CFT4.SUSY.RChannel
