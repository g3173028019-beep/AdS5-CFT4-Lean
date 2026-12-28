import AdS5CFT4.Protected.GiantHHLColorMeasured
/-! Recovery of the short light-norm recursion. The necessary original
matrix derivative proof is adapted directly from CP3's
ExtremalTraceWard, without compiling its old all-degree planar closure.
Both raising and lowering act on the same N² actual matrix entries. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Exterior Finset MvPolynomial MeasureTheory Matrix
open AdS5CFT4.Protected.TraceSplit
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
variable {N:ℕ}
theorem direction_two(F:Polys N):W F=∑i:Fin N,∑j:Fin N,(mat N^2) i j*pderiv (i,j) F:=by
 unfold W;simp only [pow_two,Matrix.mul_apply,sum_mul]
 apply sum_congr rfl;intro i _;rw [sum_comm];simp only [mat,mul_assoc]
theorem W_trace(N j:ℕ):W (tr N (j+1))=(j+1:ℕ) • tr N (j+2):=by
 rw [direction_two]
 simp_rw [derivative_trace,nsmul_eq_mul,mul_left_comm _ (↑(j+1):Polys N),←mul_sum]
 rw [tr,show j+2=2+j by omega,pow_add]
 rfl
lemma weighted_entry {N:ℕ}(i l j:Fin N)(m:ℕ):
 pderiv (l,j) (((mat N)^m) l i)=∑a∈range m,((mat N)^a) l l*((mat N)^(m-1-a)) j i:=by
 change dx l j ((mat N)^m) l i=_
 rw [dx_pow,Matrix.sum_apply];simp only [Perturbative.sandwich_entry]
lemma closed_tail (N t:ℕ):(∑i:Fin N,∑j:Fin N,(X (i,j):Polys N)*((mat N)^t) j i)=tr N (t+1):=by
 rw [tr,pow_succ'];rfl
theorem Wstar_trace(N m:ℕ):
 Wstar (tr N (m+1))=(m+1:ℕ) • ∑a∈range m,tr N a*tr N (m-a):=by
 unfold Wstar
 simp only [derivative_trace,map_nsmul,mul_smul_comm,←Finset.smul_sum]
 apply congrArg ((m+1) • ·)
 simp_rw [weighted_entry,Finset.mul_sum]
 rw [Finset.sum_comm (s:=univ) (t:=univ)]
 simp_rw [Finset.sum_comm (s:=univ) (t:=range m)]
 apply sum_congr rfl;intro a ha
 have e(i l j:Fin N):X (i,j)*(((mat N)^a) l l*((mat N)^(m-1-a)) j i)=
  ((mat N)^a) l l*(X (i,j)*((mat N)^(m-1-a)) j i):=by ring
 simp_rw [e,←Finset.mul_sum]
 rw [←Finset.sum_mul,closed_tail,show m-1-a+1=m-a by have:=mem_range.mp ha;omega]
 rfl
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.W_trace
#print axioms AdS5CFT4.Protected.GiantHHL.Color.Wstar_trace
