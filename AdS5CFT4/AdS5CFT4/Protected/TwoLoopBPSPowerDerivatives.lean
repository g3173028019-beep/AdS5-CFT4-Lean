import AdS5CFT4.SUSY.SL2FiniteTrace4Deriv
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {K N:ℕ}
def pureTrace(N:ℕ)(a:Fin K)(p:ℕ):Poly K N:=trace ((S (N:=N) a)^p)
def firstMark(a:Fin K)(p:Ix N)(k:ℕ):Poly K N:=trace (PE (ic K N) p*(S a)^k)
def secondMark(a:Fin K)(p q:Ix N)(k:ℕ):Poly K N:=∑j∈range (k+1),trace (PE (ic K N) p*(S a)^j*PE (ic K N) q*(S a)^(k-j))
lemma dm_centered_power_same(a:Fin K)(p:Ix N)(k:ℕ):
 dm a p ((S (N:=N) a)^k)=∑j∈range k,(S a)^j*PE (ic K N) p*(S a)^(k-1-j):=by
 induction k with
 |zero=>ext i j;by_cases E:i=j <;> simp [dm,Matrix.one_apply,E]
 |succ k ih=>
   rw [pow_succ,dm_mul,dm_S,ih,sum_mul,sum_range_succ]
   simp only [δ,if_pos rfl,one_smul,Nat.add_one_sub_one,Nat.sub_self,pow_zero,mul_one]
   have T:(∑r∈range k,(S (N:=N) a)^r*PE (ic K N) p*(S a)^(k-1-r)*S a)=∑r∈range k,(S a)^r*PE (ic K N) p*(S a)^(k-r):=by
     apply sum_congr rfl;intro r hr
     rw [show k-r=k-1-r+1 by have:=mem_range.mp hr;omega,pow_succ,Matrix.mul_assoc]
   rw [T];simp
lemma dm_centered_power_diff(a b:Fin K)(h:a≠b)(p:Ix N)(k:ℕ):dm a p ((S (N:=N) b)^k)=0:=by
 induction k with
 |zero=>ext i j;by_cases E:i=j <;> simp [dm,Matrix.one_apply,E]
 |succ k ih=>rw [pow_succ,dm_mul,ih,dm_S];simp [δ,h]
theorem actual_pure_trace_first(a:Fin K)(p:Ix N)(k:ℕ):
 pderiv (a,p) (pureTrace N a (k+1))=(k+1)•firstMark a p k:=by
 unfold pureTrace firstMark
 rw [dm_trace,dm_centered_power_same,Matrix.trace_sum]
 simp only [Nat.add_one_sub_one]
 rw [sum_congr rfl (g:=fun _=>trace (PE (ic K N) p*(S a)^k)) (by
   intro r hr
   rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,←pow_add,Nat.sub_add_cancel (by have:=mem_range.mp hr;omega)])]
 simp
theorem actual_pure_trace_second(a:Fin K)(p q:Ix N)(k:ℕ):
 pderiv (a,q) (pderiv (a,p) (pureTrace N a (k+2)))=(k+2)•secondMark a p q k:=by
 rw [show k+2=(k+1)+1 by omega,actual_pure_trace_first,map_nsmul]
 apply congrArg ((k+1+1)•·)
 unfold firstMark secondMark
 rw [dm_trace,dm_mul,dm_PE,zero_mul,zero_add,dm_centered_power_same,Matrix.mul_sum,Matrix.trace_sum]
 simp only [Nat.add_one_sub_one,Matrix.mul_assoc]
lemma actual_pure_trace_off(a b:Fin K)(h:a≠b)(p:Ix N)(k:ℕ):pderiv (a,p) (pureTrace N b k)=0:=by
 rw [pureTrace,dm_trace,dm_centered_power_diff a b h];simp
lemma actual_first_mark_off(a b:Fin K)(h:a≠b)(p q:Ix N)(k:ℕ):
 pderiv (a,p) (firstMark b q k)=0:=by
 rw [firstMark,dm_trace,dm_mul,dm_PE,dm_centered_power_diff a b h];simp
#print axioms actual_pure_trace_first
#print axioms actual_pure_trace_second
#print axioms actual_pure_trace_off
end AdS5CFT4.Protected.TwoLoopBPS
