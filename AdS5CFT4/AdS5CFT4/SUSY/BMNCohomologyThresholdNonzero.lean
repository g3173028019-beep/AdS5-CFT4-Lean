import AdS5CFT4.SUSY.BMNCohomologyThreshold
import AdS5CFT4.SUSY.BMNCohomologyCartan
/-! A concrete nonzero *representative* witness for the t^24 closed
threshold expression. Evaluate φ^0_0=1 and every other scalar=0,
then read the literal five-fermion exterior coefficient
ψ_{0,0} ψ_{0,1} ψ_{0,2} ψ_{1,0} ψ_{2,0}.
Its value -2 proves the operator is not zero as a polynomial,
NOT that this higher-charge representative is nonexact. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology
def point(j:Label):ℂ:=if j=(0,0) then 1 else 0
def eval0:R→+*ℂ:=MvPolynomial.eval point
def pick(j:Label):E→ₗ[R]E:=CliffordAlgebra.contractLeft (LinearMap.proj j)
def picks:E→ₗ[R]E:=
 (pick (2,0)).comp ((pick (1,0)).comp ((pick (0,2)).comp ((pick (0,1)).comp (pick (0,0)))))
def mark5:E→+ℂ where
 toFun e:=eval0 (aug (picks e))
 map_zero':=by simp
 map_add' e z:=by simp [map_add]
lemma mark5_smul(r:R)(e:E):mark5 (r • e)=eval0 r*mark5 e:=by
 change eval0 (aug (picks (r • e)))=_
 rw [map_smul,map_smul,smul_eq_mul,map_mul]
 rfl
lemma eval0_phi(m c:I):eval0 (phi m c)=point (m,c):=by simp [eval0,phi]
lemma mark_SS(m n p q a b:I):
 mark5 (S m n*S p q*T a b)=∑i:I,∑j:I,
  (point (m,i)*point (p,j))*mark5 (psi n i*psi q j*T a b):=by
 rw [S_mul,Finset.sum_mul]
 simp_rw [Finset.sum_mul,smul_mul_assoc,map_sum,mark5_smul,map_mul,eval0_phi]
lemma mark_term(n:I):
 mark5 (term n)=
 (∑i:I,∑j:I,(point (n,i)*point (n,j))*mark5 (psi n i*psi (n+2) j*T (n+1) n))-
 (∑i:I,∑j:I,(point (n+1,i)*point (n,j))*mark5 (psi (n+1) i*psi (n+2) j*T (n+1) n)):=by
 rw [term,D,sub_mul,sub_mul,map_sub,mark_SS,mark_SS]
lemma actual_readout_reduce:
 mark5 O0prime=mark5 (psi 0 0*psi 2 0*T 1 0):=by
 rw [O0prime,map_sum]
 simp_rw [mark_term]
 norm_num [Fin.sum_univ_three,point]

lemma pick_mul(j:Label)(m c:I)(e:E):
 pick j (psi m c*e)=(if j=(m,c) then (1:R) else 0) • e-psi m c*pick j e:=by
 change CliffordAlgebra.contractLeft (LinearMap.proj j) (ExteriorAlgebra.ι R (basis (m,c))*e)=_
 rw [CliffordAlgebra.contractLeft_ι_mul]
 simp [basis,Pi.single_apply,psi,pick]
lemma pick_last(j:Label)(m c:I):
 pick j (psi m c)=algebraMap R E (if j=(m,c) then (1:R) else 0):=by
 rw [pick,psi,CliffordAlgebra.contractLeft_ι]
 simp [basis,Pi.single_apply]
lemma pick_coeff(j:Label)(r:R):pick j (algebraMap R E r)=0:=CliffordAlgebra.contractLeft_algebraMap _ _ _
lemma actual_readout_base:mark5 (psi 0 0*psi 2 0*T 1 0)= -2:=by
 unfold T
 simp_rw [Finset.mul_sum,mul_smul_comm,map_sum,mark5_smul]
 norm_num [eps,Fin.sum_univ_three]
 unfold mark5 picks
 simp [LinearMap.comp_apply,mul_assoc,pick_mul,pick_last,pick_coeff,read0,eval0,point,
  map_sub,map_neg,map_mul,map_smul,AlgHom.commutes] <;> norm_num
theorem threshold_nonzero:O0prime≠0:=by
 intro H
 have E:=actual_readout_reduce.trans actual_readout_base
 rw [H,map_zero] at E
 norm_num at E
#print axioms actual_readout_base
#print axioms threshold_nonzero
end AdS5CFT4.SUSY.BMNCohomology
