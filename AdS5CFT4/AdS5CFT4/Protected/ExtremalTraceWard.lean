import AdS5CFT4.Moduli.LLMMatrixTraceGenerator
import AdS5CFT4.Protected.PlanarExtremal

/-! # A finite-rank Ward recursion on the full complex matrix Gaussian
Use the actual adjoint of W=Tr(Z²∂). Its second-order adjoint splits
a genuine outgoing single trace into two loops. Multiplication by Z
closes one of the strands; only *one* empty trace appears. This measured
identity at every rank controls all extremal single-trace three-points,
without assuming a radial eigenvalue formula or large-N factorization. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace
open Matrix MvPolynomial Finset TraceSplit
open AdS5CFT4.Moduli.LLM.Radial
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical
def group (N q r:ℕ):P N:=tr N q*tr N r
def three (N q r:ℕ):ℂ:=Gaussian.inner (group N q r) (tr N (q+r))
def four (N q r a b:ℕ):ℂ:=Gaussian.inner (group N q r) (group N a b)
lemma weighted_entry {N:ℕ} (i l j:Fin N) (m:ℕ):
 pderiv (l,j) (((mat N)^m) l i)=∑a∈range m,((mat N)^a) l l *((mat N)^(m-1-a)) j i:=by
 change dx l j ((mat N)^m) l i=_
 rw [dx_pow,Matrix.sum_apply];simp only [Perturbative.sandwich_entry]
lemma closed_tail (N t:ℕ): (∑i:Fin N,∑ j:Fin N,(X (i,j):P N)*((mat N)^t) j i)=tr N (t+1):=by
 rw [tr,pow_succ'];rfl
theorem lowering (N m:ℕ):Wstar (tr N (m+1))=(m+1) • ∑a∈range m,group N a (m-a):=by
 unfold Wstar back
 simp only [derivative_trace,map_nsmul,mul_smul_comm,←Finset.smul_sum]
 apply congrArg ((m+1) • ·)
 simp_rw [weighted_entry,Finset.mul_sum]
 rw [Finset.sum_comm (s:=univ) (t:=univ)]
 simp_rw [Finset.sum_comm (s:=univ) (t:=range m)]
 apply sum_congr rfl;intro a ha
 have e (i l j:Fin N):X (i,j)*(((mat N)^a) l l *((mat N)^(m-1-a)) j i)=
   ((mat N)^a) l l*(X (i,j)*((mat N)^(m-1-a)) j i):=by ring
 simp_rw [e,←Finset.mul_sum]
 rw [←Finset.sum_mul,closed_tail,show m-1-a+1=m-a by have:=mem_range.mp ha;omega]
 rfl
lemma raising (N q:ℕ) (hq:0<q):W (tr N q)=q • tr N (q+1):=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
 rw [word_direction,dir_trace];congr 2;omega
lemma left_count {N:ℕ} (F G:P N) (a:ℕ):Gaussian.inner (a • F) G=(a:ℂ)*Gaussian.inner F G:=by
 induction a with
 | zero=>simp [Gaussian.inner_coeff]
 | succ a ih=>rw [succ_nsmul,Perturbative.BargmannTransport.inner_add_left,ih];push_cast;ring
lemma right_count {N:ℕ} (F G:P N) (a:ℕ):Gaussian.inner F (a • G)=(a:ℂ)*Gaussian.inner F G:=by
 induction a with
 | zero=>simp [Gaussian.inner_coeff]
 | succ a ih=>rw [succ_nsmul,Perturbative.BargmannTransport.inner_add_right,ih];push_cast;ring
theorem measured_ward (N q r:ℕ) (hq:0<q) (hr:0<r):
 (q:ℂ)*three N (q+1) r+(r:ℂ)*three N q (r+1)=
 ((q+r+1:ℕ):ℂ)*∑a∈range (q+r),four N q r a (q+r-a):=by
 have Wg:W (group N q r)=q • group N (q+1) r+r • group N q (r+1):=by
   rw [group,word_direction,dir_mul,←word_direction,←word_direction,raising N q hq,raising N r hr,
     smul_mul_assoc,mul_smul_comm,group,group]
 have h:=W_adjoint (group N q r) (tr N (q+r+1))
 rw [Wg,lowering,Perturbative.BargmannTransport.inner_add_left,left_count,left_count,right_count,inner_sum_right] at h
 simpa only [three,four,show q+1+r=q+r+1 by omega,Nat.add_assoc] using h
end AdS5CFT4.Protected.ExtremeTrace
#print axioms AdS5CFT4.Protected.ExtremeTrace.measured_ward
