import AdS5CFT4.Protected.FermionAdjointCenter
/-! The actual all-degree multiplication constraints of the
selected single-adjoint fermionic trace sector. These are literal
matrix words in the original exterior Fock algebra, not a freely
generated trace algebra. No primitive generator independence or
complete finite-rank exterior invariant classification is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.FermionTrace
open AdS5CFT4.Protected.Gaugino Matrix Finset
open scoped Classical BigOperators

theorem graded_power_entries(N k l:ℕ)(i j b c:Fin N):
 (mat N^k) i j*(mat N^l) b c=((-1:ℂ)^(k*l)) • ((mat N^l) b c*(mat N^k) i j):=by
 induction k generalizing i j with
 | zero=>
    simp only [pow_zero,zero_mul,one_smul]
    by_cases h:i=j <;>simp [Matrix.one_apply,h]
 | succ k IH=>
    rw [pow_succ',Matrix.mul_apply,sum_mul,mul_sum,smul_sum]
    apply sum_congr rfl
    intro a _
    calc (mat N i a*(mat N^k) a j)*(mat N^l) b c
       =mat N i a*((mat N^k) a j*(mat N^l) b c):=by rw [mul_assoc]
     _=((-1:ℂ)^(k*l)) • (mat N i a*((mat N^l) b c*(mat N^k) a j)):=by rw [IH,mul_smul_comm]
     _=((-1:ℂ)^(k*l)) • ((mat N i a*(mat N^l) b c)*(mat N^k) a j):=by rw [mul_assoc]
     _=((-1:ℂ)^(k*l)) • (((-1:ℂ)^l) • (((mat N^l) b c*mat N i a)*(mat N^k) a j)):=by
       rw [show mat N i a*(mat N^l) b c=((-1:ℂ)^l) • ((mat N^l) b c*mat N i a) from graded_entry (i,a) b c l,smul_mul_assoc]
     _=((-1:ℂ)^((k+1)*l)) • ((mat N^l) b c*(mat N i a*(mat N^k) a j)):=by
       rw [smul_smul,←pow_add,Nat.add_mul,one_mul,mul_assoc]

/-- Actual graded multiplication of any two original trace words. -/
theorem true_graded_trace_product(N k l:ℕ):
 traceWord N k*traceWord N l=((-1:ℂ)^(k*l)) • (traceWord N l*traceWord N k):=by
 unfold traceWord
 simp only [Matrix.trace,Matrix.diag,sum_mul,mul_sum,smul_sum]
 simp_rw [graded_power_entries N k l]
 rw [sum_comm]

/-- Every odd trace may occur at most once in a nonzero monomial.
This is Pauli exclusion in the actual trace products; it does not
assume that all different trace degrees are independent states. -/
theorem odd_trace_square_zero(N m:ℕ):traceWord N (2*m+1)^2=0:=by
 have H:=true_graded_trace_product N (2*m+1) (2*m+1)
 have P:(-1:ℂ)^(2*m+1)= -1:=by rw [pow_succ,pow_mul];norm_num
 rw [pow_mul,P,P,neg_smul,one_smul,←pow_two] at H
 have E:(2:ℂ) • traceWord N (2*m+1)^2=0:=by
    rw [show (2:ℂ)=1+1 by norm_num,add_smul,one_smul]
    exact add_eq_zero_iff_eq_neg.mpr H
 exact (smul_eq_zero.mp E).resolve_left (by norm_num)

/-- The actual shifted even powers are unchanged as matrices. -/
theorem all_centered_even_powers(N m:ℕ):centered N^(2*m)=mat N^(2*m):=by
 rw [pow_mul,pow_mul,centered_square]

lemma all_center_higher_term(N m:ℕ):Matrix.trace (mat N^(2*(m+1))*central N)=0:=by
 unfold central
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_diagonal]
 rw [←sum_mul]
 change traceWord N (2*(m+1))*center N=0
 rw [all_even_traces,zero_mul]

/-- Every positive odd length ≥3 color trace is exactly the same
exterior state before and after removing the U(1) center. The
length-one trace, unlike these words, is absent in SU(N). -/
theorem all_higher_odd_center_independent(N m:ℕ):
 Matrix.trace (centered N^(2*(m+1)+1))=traceWord N (2*(m+1)+1):=by
 rw [pow_succ,all_centered_even_powers,centered,mul_sub,Matrix.trace_sub,all_center_higher_term,sub_zero]
 unfold traceWord
 exact congrArg Matrix.trace (pow_succ (mat N) (2*(m+1))).symm

#print axioms graded_power_entries
#print axioms true_graded_trace_product
#print axioms odd_trace_square_zero
#print axioms all_higher_odd_center_independent
end AdS5CFT4.Protected.FermionTrace
