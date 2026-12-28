import AdS5CFT4.Moduli.CoulombRegulatedSpinTrace
/-! Spin tensor insertion with arbitrary finite common mode kernels.
No commuting mode matrices are assumed; both orders of spacetime
nonlocality are retained in the actual matrix products. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
open scoped Kronecker
namespace AdS5CFT4.Moduli.RegulatedW
variable {κ σ:Type*}[Fintype κ][DecidableEq κ][Fintype σ][DecidableEq σ]
abbrev Mode(κ:Type*):=Matrix κ κ ℂ
abbrev Curv(κ:Type*):=I10→I10→Mode κ
def eV(i j:I10):Matrix I10 I10 ℂ:=Matrix.single i j 1
lemma trace_eV(i j:I10):(eV i j).trace=δ i j:=by
 unfold eV δ
 by_cases h:i=j
 · subst j;simp [Matrix.trace_single_eq_same]
 · rw [Matrix.trace_single_eq_of_ne _ _ _ h];simp [h]
lemma trace_eV_pair(i j k l:I10):(eV i j*eV k l).trace=δ j k*δ i l:=by
 unfold eV δ
 rw [Matrix.trace_single_mul]
 simp [Matrix.single_apply,ite_and,ite_mul,mul_ite,eq_comm]
 split_ifs <;>rfl
def spinKernel(A:I10→I10→Matrix σ σ ℂ)(R:Curv κ):Matrix (σ×κ) (σ×κ) ℂ:=
 ∑i,∑j,A i j ⊗ₖ R i j
def vSpin(R:Curv κ):=spinKernel eV R
def fSpin(R:Curv κ):=spinKernel plusPair R
def orderedNorm(R S:Curv κ):ℂ:=∑i,∑j,(R i j*S i j).trace
lemma swap_four(f:I10→I10→I10→I10→ℂ):
 (∑k: I10,∑l:I10,∑i:I10,∑j:I10,f i j k l)=
  ∑i:I10,∑j:I10,∑k:I10,∑l:I10,f i j k l:=by
 calc
  _=∑p:I10×I10,∑q:I10×I10,f q.1 q.2 p.1 p.2:=by simp [Fintype.sum_prod_type]
  _=∑q:I10×I10,∑p:I10×I10,f q.1 q.2 p.1 p.2:=Finset.sum_comm
  _=_:=by simp [Fintype.sum_prod_type]
lemma kernel_trace(A:I10→I10→Matrix σ σ ℂ)(R:Curv κ):
 (spinKernel A R).trace=∑i,∑j,(A i j).trace*(R i j).trace:=by
 simp [spinKernel,Matrix.trace_sum,Matrix.trace_kronecker]
lemma kernel_product(A:I10→I10→Matrix σ σ ℂ)(R S:Curv κ):
 (spinKernel A R*spinKernel A S).trace=
 ∑i,∑j,∑k,∑l,(A i j*A k l).trace*(R i j*S k l).trace:=by
 unfold spinKernel
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,←Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]
 rw [swap_four]
lemma ordered_diag(R S:Curv κ)(hd:∀i,R i i=0):
 (∑i,∑j,∑k,∑l,(δ i j*δ k l)*(R i j*S k l).trace)=0:=by
 simp [δ,ite_mul,mul_ite,hd]
lemma ordered_same(R S:Curv κ):
 (∑i,∑j,∑k,∑l,(δ i k*δ j l)*(R i j*S k l).trace)=orderedNorm R S:=by
 simp [orderedNorm,δ,ite_mul,mul_ite]
lemma ordered_flip(R S:Curv κ)(sk:∀i j,S j i= -S i j):
 (∑i,∑j,∑k,∑l,(δ i l*δ j k)*(R i j*S k l).trace)= -orderedNorm R S:=by
 have H(i j:I10):(∑k,∑l,(δ i l*δ j k)*(R i j*S k l).trace)= (R i j*S j i).trace:=by
  simp [δ,ite_mul,mul_ite]
 have J(i j:I10):(R i j*S j i).trace= -(R i j*S i j).trace:=by rw [sk i j,Matrix.mul_neg,Matrix.trace_neg]
 simp only [H,J,Finset.sum_neg_distrib,orderedNorm]
theorem vector_ordered_trace(R S:Curv κ)(sk:∀i j,S j i= -S i j):
 (vSpin R*vSpin S).trace= -orderedNorm R S:=by
 rw [vSpin,vSpin,kernel_product,←ordered_flip R S sk]
 simp only [trace_eV_pair]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 apply Finset.sum_congr rfl;intro k _
 apply Finset.sum_congr rfl;intro l _
 ring
theorem fermion_ordered_trace(R S:Curv κ)(sk:∀i j,S j i= -S i j)(hd:∀i,R i i=0):
 (fSpin R*fSpin S).trace= -32*orderedNorm R S:=by
 rw [fSpin,fSpin,kernel_product]
 simp_rw [true_chiral_four]
 simp only [mul_add,mul_sub,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 have H(a b:I10→I10→I10→I10→ℂ):
   (∑i,∑j,∑k,∑l,(16*a i j k l)*b i j k l)=
      16*(∑i,∑j,∑k,∑l,a i j k l*b i j k l):=by simp only [Finset.mul_sum,mul_assoc]
 rw [H (fun i j k l=>δ i j*δ k l) (fun i j k l=>(R i j*S k l).trace),
     H (fun i j k l=>δ i k*δ j l) (fun i j k l=>(R i j*S k l).trace),
     H (fun i j k l=>δ i l*δ j k) (fun i j k l=>(R i j*S k l).trace),
     ordered_diag R S hd,ordered_same R S,ordered_flip R S sk]
 ring
theorem both_linear_traces(R:Curv κ)(hd:∀i,R i i=0):
 (vSpin R).trace=0 ∧ (fSpin R).trace=0:=by
 constructor
 · simp [vSpin,kernel_trace,trace_eV,δ,ite_mul,hd]
 · simp [fSpin,kernel_trace,plus_pair_trace,δ,mul_ite,ite_mul,hd]
#print axioms vector_ordered_trace
#print axioms fermion_ordered_trace
#print axioms both_linear_traces
end AdS5CFT4.Moduli.RegulatedW
