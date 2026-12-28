import AdS5CFT4.Protected.L5TracefreeAdjoint
import AdS5CFT4.Protected.NormalLinearIsometry
noncomputable section
namespace AdS5CFT4.Protected.HoloTrace
open Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_add_right inner_sub_right inner_conj)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical ComplexConjugate BigOperators
variable {F:Type*} [Fintype F] [LinearOrder F] {N:ℕ}
def cT(f:F):P F N:=C ((N:ℂ)⁻¹)*obs [f]
lemma cLow_t(hN:N≠0)(f g:F):cLow f (cT g:P F N)=if g=f then 1 else 0:=by
 rw [cT,cLow_mul,cLow_C,cLow_trace]
 by_cases h:g=f
 · simp only [h,if_true,zero_mul,zero_add]
   rw [←map_natCast (C:ℂ→+*P F N),←map_mul,inv_mul_cancel₀ (by exact_mod_cast hN),map_one]
 · simp [h]
lemma cLow_commute(f g:F)(A:P F N):cLow f (cLow g A)=cLow g (cLow f A):=by
 simp only [cLow,map_sum];rw [sum_comm]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;exact pderiv_comm _ _ _
lemma ideal_ground_orthogonal(A B:P F N)(h:A∈traceIdeal)(G:∀f:F,cLow f B=0):Gaussian.inner A B=0:=by
 obtain ⟨c,hc⟩:∃c:F→P F N,∑f:F,c f*obs [f]=A:=by simpa [traceIdeal,smul_eq_mul] using Ideal.mem_span_range_iff_exists_fun.mp h
 rw [←hc,inner_sum_left];apply sum_eq_zero;intro f _
 rw [mul_comm,actual_trace_adjoint,G];simp [Gaussian.inner_coeff]
theorem actual_fixed_ground(hN:N≠0)(A:P F N)(G:∀f:F,cLow f A=0):center N A=A:=by
 have M:A-center N A∈traceIdeal:=Ideal.Quotient.eq.mp (mk_center A).symm
 have ground:∀f:F,cLow f (A-center N A)=0:=by intro f;rw [cLow_sub,G,actual_center_ground hN,sub_self]
 have Z:=ideal_ground_orthogonal (A-center N A) (A-center N A) M ground
 by_contra h
 have H:=Gaussian.self_pos (A-center N A) (sub_ne_zero.mpr (Ne.symm h))
 rw [Z] at H;norm_num at H
def projTwo(f:F)(A:P F N):P F N:=A-cT f*cLow f A+C (1/2:ℂ)*(cT f^2*cLow f (cLow f A))
lemma projTwo_same(hN:N≠0)(f:F)(A:P F N)(h:cLow f (cLow f (cLow f A))=0):cLow f (projTwo f A)=0:=by
 simp only [projTwo,pow_two,cLow_add,cLow_sub,cLow_mul,cLow_C,cLow_t hN,if_true,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,h]
 have E:C (1/2:ℂ)+C (1/2:ℂ)=(1:P F N):=by rw [←map_add];norm_num
 linear_combination (cT f*cLow f (cLow f A))*E
lemma projTwo_other(hN:N≠0)(f g:F)(A:P F N)(h:g≠f)(G:cLow g A=0):cLow g (projTwo f A)=0:=by
 have E:cLow g (cLow f A)=0:=by rw [cLow_commute g f A,G];simp [cLow]
 have K:cLow g (cLow f (cLow f A))=0:=by rw [cLow_commute g f (cLow f A),E];simp [cLow]
 simp only [projTwo,pow_two,cLow_add,cLow_sub,cLow_mul,cLow_C,cLow_t hN,if_neg (Ne.symm h),G,E,K,zero_mul,mul_zero,zero_add,add_zero,sub_self]
theorem actual_center_two(hN:N≠0)(f:F)(A:P F N)(h:cLow f (cLow f (cLow f A))=0)(G:∀g:F,g≠f→cLow g A=0):center N A=projTwo f A:=by
 have T:center N (cT f:P F N)=0:=by simp [cT,center_trace hN]
 have P0:center N (projTwo f A)=center N A:=by simp [projTwo,T]
 rw [←P0]
 apply actual_fixed_ground hN;intro g
 by_cases d:g=f
 · subst g;exact projTwo_same hN f A h
 · exact projTwo_other hN f g A d (G g d)
lemma trace_reverse(f:F)(A B:P F N):Gaussian.inner A (obs [f]*B)=Gaussian.inner (cLow f A) B:=by rw [←inner_conj,actual_trace_adjoint,inner_conj]
lemma t_reverse(f:F)(A B:P F N):Gaussian.inner A (cT f*B)=(N:ℂ)⁻¹*Gaussian.inner (cLow f A) B:=by rw [cT,mul_assoc,inner_scalarR,trace_reverse]
theorem actual_center_gram_two(hN:N≠0)(f:F)(A B:P F N)(h:cLow f (cLow f (cLow f B))=0)(G:∀g:F,g≠f→cLow g B=0):
 Gaussian.inner (center N A) (center N B)=Gaussian.inner A B-(N:ℂ)⁻¹*Gaussian.inner (cLow f A) (cLow f B)+(1/2:ℂ)*((N:ℂ)⁻¹)^2*Gaussian.inner (cLow f (cLow f A)) (cLow f (cLow f B)):=by
 rw [←actual_center_left hN,actual_center_two hN f B h G]
 simp only [projTwo,Perturbative.BargmannTransport.inner_add_right,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,pow_two,mul_assoc,t_reverse]
#print axioms actual_center_two
#print axioms actual_center_gram_two
end AdS5CFT4.Protected.HoloTrace
