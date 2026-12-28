import AdS5CFT4.Protected.L5TracefreeCoordinates
noncomputable section
namespace AdS5CFT4.Protected.HoloTrace
open Finset MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm (H actual_hermitian)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right inner_sub_left inner_conj)
open scoped Classical ComplexConjugate BigOperators
variable {F:Type*} [Fintype F] [LinearOrder F] {N:ℕ}
def cLow(f:F)(A:P F N):P F N:=∑i:Fin N,pderiv (f,i,i) A
lemma cLow_add(f:F)(A B:P F N):cLow f (A+B)=cLow f A+cLow f B:=by simp [cLow,sum_add_distrib]
lemma cLow_sub(f:F)(A B:P F N):cLow f (A-B)=cLow f A-cLow f B:=by simp [cLow,sum_sub_distrib]
lemma cLow_mul(f:F)(A B:P F N):cLow f (A*B)=cLow f A*B+A*cLow f B:=by simp [cLow,pderiv_mul,sum_add_distrib,sum_mul,mul_sum,mul_comm,add_comm]
lemma cLow_C(f:F)(a:ℂ):cLow f (C a:P F N)=0:=by simp [cLow]
lemma cLow_X(f g:F)(a b:Fin N):cLow f (X (g,a,b):P F N)=if g=f∧a=b then 1 else 0:=by
 by_cases h:g=f <;> by_cases k:a=b
 · subst g;subst b;simp [cLow,pderiv_X,Pi.single_apply]
 · subst g;simp [cLow,pderiv_X,Pi.single_apply,k,Ne.symm k,show ∀i:Fin N,¬(i=a∧i=b) by intro i q;exact k (q.1.symm.trans q.2)]
 · simp [cLow,pderiv_X,Pi.single_apply,h,Ne.symm h]
 · simp [cLow,pderiv_X,Pi.single_apply,h,Ne.symm h]
lemma cLow_sum{α:Type*}(s:Finset α)(f:F)(A:α→P F N):cLow f (∑i∈s,A i)=∑i∈s,cLow f (A i):=by
 simp only [cLow,map_sum];exact sum_comm
lemma cLow_trace(f g:F):cLow f (obs [g]:P F N)=if g=f then (N:P F N) else 0:=by
 rw [single_obs,cLow_sum];simp_rw [cLow_X];by_cases h:g=f <;>simp [h]
lemma cLow_center_X(hN:N≠0)(f g:F)(a b:Fin N):cLow f (center N (X (g,a,b)))=0:=by
 rw [center,aeval_X,cLow_sub,cLow_X]
 by_cases k:a=b
 · rw [if_pos k,cLow_mul,cLow_C,cLow_trace]
   by_cases h:g=f
   · simp only [h,k,and_self,if_true,zero_mul,zero_add]
     rw [←map_natCast (C:ℂ→+*P F N),←map_mul,inv_mul_cancel₀ (by exact_mod_cast hN),map_one,sub_self]
   · simp [h,k]
 · rw [if_neg k]
   simp [k,cLow]
theorem actual_center_ground(hN:N≠0)(f:F)(A:P F N):cLow f (center N A)=0:=by
 induction A using MvPolynomial.induction_on with
 | C c=>simp [center,cLow]
 | add A B ha hb=>rw [map_add,cLow_add,ha,hb,add_zero]
 | mul_X A e ha=>rcases e with ⟨g,a,b⟩;rw [map_mul,cLow_mul,ha,cLow_center_X hN,zero_mul,mul_zero,add_zero]
lemma actual_trace_adjoint(f:F)(A B:P F N):Gaussian.inner (obs [f]*A) B=Gaussian.inner A (cLow f B):=by
 rw [single_obs,sum_mul,inner_sum_left,cLow,inner_sum_right];apply sum_congr rfl;intro i _;exact actual_adjoint _ _ _
lemma ideal_orthogonal(hN:N≠0)(A B:P F N)(h:A∈traceIdeal):Gaussian.inner A (center N B)=0:=by
 obtain ⟨c,hc⟩:∃c:F→P F N,∑f:F,c f*obs [f]=A:=by simpa [traceIdeal,smul_eq_mul] using Ideal.mem_span_range_iff_exists_fun.mp h
 rw [←hc,inner_sum_left];apply sum_eq_zero;intro f _
 rw [mul_comm,actual_trace_adjoint,actual_center_ground hN];simp [Gaussian.inner_coeff]
theorem actual_center_left(hN:N≠0)(A B:P F N):Gaussian.inner A (center N B)=Gaussian.inner (center N A) (center N B):=by
 have h:A-center N A∈traceIdeal:=Ideal.Quotient.eq.mp (mk_center A).symm
 have K:=ideal_orthogonal hN (A-center N A) B h
 rwa [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,sub_eq_zero] at K
lemma actual_center_right(hN:N≠0)(A B:P F N):Gaussian.inner (center N A) B=Gaussian.inner (center N A) (center N B):=by
 rw [←inner_conj,actual_center_left hN,inner_conj]
theorem actual_centered_hermitian(hN:N≠0)(A B:P F N):Gaussian.inner (center N (H (center N A))) (center N B)=Gaussian.inner (center N A) (center N (H (center N B))):=by
 rw [←actual_center_left hN,actual_hermitian,actual_center_right hN]
#print axioms actual_center_ground
#print axioms actual_centered_hermitian
end AdS5CFT4.Protected.HoloTrace
