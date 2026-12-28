import AdS5CFT4.Moduli.CoulombRegulatedSpinKernel
/-! Common finite mode compression of the squared physical operators.
The original Euclidean vector Hessian is −D² δ−2F and the squared
complexified positive-Weyl fermion operator −D²−Γ^{MN}F_{MN}/2.
The scalar/background-dependent −D² kernel is common; we do not square
independently truncated first-order Dirac operators. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
open scoped Kronecker
namespace AdS5CFT4.Moduli.RegulatedW
variable {κ σ:Type*}[Fintype κ][DecidableEq κ][Fintype σ][DecidableEq σ]
def leftCurv(K:Mode κ)(R:Curv κ):Curv κ:=fun i j=>K*R i j
lemma left_diag(K:Mode κ)(R:Curv κ)(hd:∀i,R i i=0):∀i,leftCurv K R i i=0:=by
 intro i;simp [leftCurv,hd]
lemma left_skew(K:Mode κ)(R:Curv κ)(hs:∀i j,R j i= -R i j):
 ∀i j,leftCurv K R j i= -leftCurv K R i j:=by
 intro i j;unfold leftCurv;rw [hs i j,mul_neg]
lemma left_kernel(K:Mode κ)(R:Curv κ)(A:I10→I10→Matrix σ σ ℂ):
 ((1:Matrix σ σ ℂ) ⊗ₖ K)*spinKernel A R=spinKernel A (leftCurv K R):=by
 unfold spinKernel leftCurv
 simp only [Matrix.mul_sum,←Matrix.mul_kronecker_mul,one_mul]
def vectorInsertion(R:Curv κ):Matrix (I10×κ) (I10×κ) ℂ:=(-2:ℂ) • vSpin R
def fermionInsertion(R:Curv κ):Matrix (S16×κ) (S16×κ) ℂ:=(-1/2:ℂ) • fSpin R
def vectorOp(K:Mode κ)(R:Curv κ)(t:ℂ):Matrix (I10×κ) (I10×κ) ℂ:=
 (1:Matrix I10 I10 ℂ) ⊗ₖ K+t • vectorInsertion R
def fermionOp(K:Mode κ)(R:Curv κ)(t:ℂ):Matrix (S16×κ) (S16×κ) ℂ:=
 (1:M16) ⊗ₖ K+t • fermionInsertion R
lemma insertion_vector_factor(K J:Mode κ)(R:Curv κ)(h:K*J=1):
 ((1:Matrix I10 I10 ℂ) ⊗ₖ K)*vectorInsertion (leftCurv J R)=vectorInsertion R:=by
 rw [vectorInsertion,vectorInsertion,mul_smul_comm,vSpin,vSpin,left_kernel]
 have E:leftCurv K (leftCurv J R)=R:=by
  funext i j;rw [leftCurv,leftCurv,←mul_assoc,h,one_mul]
 rw [E]
lemma insertion_fermion_factor(K J:Mode κ)(R:Curv κ)(h:K*J=1):
 ((1:M16) ⊗ₖ K)*fermionInsertion (leftCurv J R)=fermionInsertion R:=by
 rw [fermionInsertion,fermionInsertion,mul_smul_comm,fSpin,fSpin,left_kernel]
 have E:leftCurv K (leftCurv J R)=R:=by
  funext i j;rw [leftCurv,leftCurv,←mul_assoc,h,one_mul]
 rw [E]
theorem actual_vector_factor(K J:Mode κ)(R:Curv κ)(t:ℂ)(h:K*J=1):
 vectorOp K R t=((1:Matrix I10 I10 ℂ) ⊗ₖ K)*(1+t • vectorInsertion (leftCurv J R)):=by
 rw [vectorOp,mul_add,mul_one,mul_smul_comm,insertion_vector_factor K J R h]
theorem actual_fermion_factor(K J:Mode κ)(R:Curv κ)(t:ℂ)(h:K*J=1):
 fermionOp K R t=((1:M16) ⊗ₖ K)*(1+t • fermionInsertion (leftCurv J R)):=by
 rw [fermionOp,mul_add,mul_one,mul_smul_comm,insertion_fermion_factor K J R h]
theorem actual_weighted_linear(R:Curv κ)(hd:∀i,R i i=0):
 (vectorInsertion R).trace=0 ∧ (fermionInsertion R).trace=0:=by
 have ⟨A,B⟩:=both_linear_traces R hd
 simp [vectorInsertion,fermionInsertion,Matrix.trace_smul,A,B]
theorem actual_weighted_ordered(R S:Curv κ)(hs:∀i j,S j i= -S i j)(hd:∀i,R i i=0):
 (fermionInsertion R*fermionInsertion S).trace=2*(vectorInsertion R*vectorInsertion S).trace:=by
 unfold fermionInsertion vectorInsertion
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul,smul_eq_mul]
 rw [fermion_ordered_trace R S hs hd,vector_ordered_trace R S hs]
 ring
theorem nonlocal_ordered_cancellation(J H:Mode κ)(R S:Curv κ)
 (hs:∀i j,S j i= -S i j)(hd:∀i,R i i=0):
 (fermionInsertion (leftCurv J R)*fermionInsertion (leftCurv H S)).trace=
 2*(vectorInsertion (leftCurv J R)*vectorInsertion (leftCurv H S)).trace:=
 actual_weighted_ordered _ _ (left_skew H S hs) (left_diag J R hd)
#print axioms actual_vector_factor
#print axioms actual_fermion_factor
#print axioms nonlocal_ordered_cancellation
end AdS5CFT4.Moduli.RegulatedW
