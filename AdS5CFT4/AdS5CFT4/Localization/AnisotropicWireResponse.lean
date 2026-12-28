import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
/-! Finite positive exponential-polynomial mixture: the actual first
and second logarithmic-coupling response are respectively a weighted
degree/rate and its variance plus the positive Gaussian rate.
This is the exact finite observable, not a differentiated asymptotic. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.AnisotropicResponse
variable {ι:Type*} [Fintype ι]

def term(w a:ι→ℝ)(d:ι→ℕ)(i:ι)(s:ℝ):ℝ:=w i*exp (a i*exp s+(d i:ℝ)*s)
def rate(a:ι→ℝ)(d:ι→ℕ)(i:ι)(s:ℝ):ℝ:=a i*exp s+d i
def Z(w a:ι→ℝ)(d:ι→ℕ)(s:ℝ):ℝ:=∑i,term w a d i s
def U(w a:ι→ℝ)(d:ι→ℕ)(s:ℝ):ℝ:=∑i,term w a d i s*rate a d i s
def V(w a:ι→ℝ)(d:ι→ℕ)(s:ℝ):ℝ:=∑i,term w a d i s*(rate a d i s^2+a i*exp s)
def B(w a:ι→ℝ)(d:ι→ℕ)(s:ℝ):ℝ:=U w a d s/Z w a d s
def W(w a:ι→ℝ)(d:ι→ℕ)(s:ℝ)(f:ι→ℝ):ℝ:=(∑i,term w a d i s*f i)/Z w a d s

lemma term_nonneg{w a:ι→ℝ}(H:∀i,0≤w i)(d:ι→ℕ)(i:ι)(s:ℝ):0≤term w a d i s:=mul_nonneg (H i) (exp_pos _).le
lemma term_pos{w a:ι→ℝ}{i:ι}(H:0<w i)(d:ι→ℕ)(s:ℝ):0<term w a d i s:=mul_pos H (exp_pos _)
lemma Zpos{w a:ι→ℝ}(H:∀i,0≤w i)(K:∃i,0<w i)(d:ι→ℕ)(s:ℝ):0<Z w a d s:=by
  unfold Z
  apply sum_pos'
  · exact fun i _↦term_nonneg H d i s
  · obtain ⟨i,I⟩:=K
    exact ⟨i,mem_univ i,term_pos I d s⟩
lemma d_rate(a:ι→ℝ)(d:ι→ℕ)(i:ι)(s:ℝ):HasDerivAt (rate a d i) (a i*exp s) s:=by
  exact ((hasDerivAt_exp s).const_mul (a i)).add_const (d i:ℝ)
lemma d_term(w a:ι→ℝ)(d:ι→ℕ)(i:ι)(s:ℝ):HasDerivAt (term w a d i) (rate a d i s*term w a d i s) s:=by
  have HH:HasDerivAt (fun x:ℝ↦a i*exp x+(d i:ℝ)*x) (a i*exp s+d i) s:=by
    simpa using ((hasDerivAt_exp s).const_mul (a i)).fun_add ((hasDerivAt_id s).const_mul (d i:ℝ))
  change HasDerivAt (fun y:ℝ↦w i*exp (a i*exp y+(d i:ℝ)*y)) _ s
  simpa [term,rate,mul_assoc,mul_comm,mul_left_comm] using HH.exp.const_mul (w i)

lemma d_Z(w a:ι→ℝ)(d:ι→ℕ)(s:ℝ):HasDerivAt (Z w a d) (U w a d s) s:=by
  unfold Z U
  convert HasDerivAt.fun_sum (fun i _↦d_term w a d i s) using 1
  apply sum_congr rfl;intro i _;ring
lemma d_U(w a:ι→ℝ)(d:ι→ℕ)(s:ℝ):HasDerivAt (U w a d) (V w a d s) s:=by
  unfold U V
  convert HasDerivAt.fun_sum (fun i _↦(d_term w a d i s).mul (d_rate a d i s)) using 1
  apply sum_congr rfl;intro i _;ring
theorem d_log{w a:ι→ℝ}(H:∀i,0≤w i)(K:∃i,0<w i)(d:ι→ℕ)(s:ℝ):
    HasDerivAt (fun s↦log (Z w a d s)) (B w a d s) s:=
  (d_Z w a d s).log (Zpos H K d s).ne'
def variance(w a:ι→ℝ)(d:ι→ℕ)(s:ℝ):ℝ:=W w a d s (fun i↦(rate a d i s-B w a d s)^2)

theorem variance_nonneg{w a:ι→ℝ}(H:∀i,0≤w i)(K:∃i,0<w i)(d:ι→ℕ)(s:ℝ):
    0≤variance w a d s:=by
  unfold variance W
  exact div_nonneg (sum_nonneg (fun i _↦mul_nonneg (term_nonneg H d i s) (sq_nonneg _))) (Zpos H K d s).le
theorem response_derivative{w a:ι→ℝ}(H:∀i,0≤w i)(K:∃i,0<w i)(d:ι→ℕ)(s:ℝ):
    HasDerivAt (B w a d) (W w a d s (fun i↦a i*exp s)+variance w a d s) s:=by
  let zz:=Z w a d s
  let uu:=U w a d s
  have Z0:zz≠0:=(Zpos H K d s).ne'
  have E:V w a d s=(∑i,term w a d i s*rate a d i s^2)+(∑i,term w a d i s*(a i*exp s)):=by unfold V;simp_rw [mul_add,sum_add_distrib]
  have T:(∑i,term w a d i s*(rate a d i s-B w a d s)^2)=
      (∑i,term w a d i s*rate a d i s^2)-2*B w a d s*uu+(B w a d s)^2*zz:=by
    calc
      (∑i,term w a d i s*(rate a d i s-B w a d s)^2)=
        ∑i,(term w a d i s*rate a d i s^2-(2*B w a d s)*(term w a d i s*rate a d i s)+(B w a d s)^2*term w a d i s):=by
        apply sum_congr rfl;intro i _;ring
      _=_:=by rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum];rfl
  change HasDerivAt (fun t↦U w a d t/Z w a d t) _ s
  convert (d_U w a d s).fun_div (d_Z w a d s) Z0 using 1
  unfold variance W
  rw [T,E]
  unfold B
  change _=_
  have Z1:Z w a d s≠0:=Z0
  unfold zz uu
  field_simp [Z1]
  ring_nf
  have Q:(∑i,term w a d i s*a i*exp s)=∑i,exp s*term w a d i s*a i:=sum_congr rfl (fun i _↦by ring)
  rw [Q]
  ring
theorem monotone_derivative{w a:ι→ℝ}(H:∀i,0≤w i)(K:∃i,0<w i)(A:∀i,0≤a i)(d:ι→ℕ)(s:ℝ):
    0≤deriv (B w a d) s:=by
  rw [(response_derivative H K d s).deriv]
  apply add_nonneg _ (variance_nonneg H K d s)
  unfold W
  apply div_nonneg _ (Zpos H K d s).le
  exact sum_nonneg (fun i _↦mul_nonneg (term_nonneg H d i s) (mul_nonneg (A i) (exp_pos _).le))
theorem strict_derivative{w a:ι→ℝ}(H:∀i,0≤w i)(A:∀i,0≤a i)(K:∃i,0<w i∧0<a i)(d:ι→ℕ)(s:ℝ):
    0<deriv (B w a d) s:=by
  obtain ⟨i,I,J⟩:=K
  have K0:∃i,0<w i:=⟨i,I⟩
  rw [(response_derivative H K0 d s).deriv]
  apply add_pos_of_pos_of_nonneg _ (variance_nonneg H K0 d s)
  unfold W
  apply div_pos _ (Zpos H K0 d s)
  apply sum_pos'
  · exact fun j _↦mul_nonneg (term_nonneg H d j s) (mul_nonneg (A j) (exp_pos _).le)
  · exact ⟨i,mem_univ i,mul_pos (term_pos I d s) (mul_pos J (exp_pos _))⟩
#print axioms d_log
#print axioms response_derivative
#print axioms strict_derivative
end AdS5CFT4.Localization.AnisotropicResponse
