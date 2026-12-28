import AdS5CFT4.Perturbative.SudakovAdjointSandwich

/-! Exact conversion from actual matrix commutator
insertions to the finite adjoint generator-index matrices
in a trace-dual SU(N) basis. This is a genuine rectangular
matrix factorization with inverse on the traceless
slice; the center is removed by the actual projection.
Consequently traces of chord words are literally
the structure-constant index contractions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SudakovColor
open Matrix Finset
open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.ThermalHard
open scoped BigOperators
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def basisEmbed(B:TraceBasis N ι):Matrix (Fin N×Fin N) ι ℂ:=
  fun p a=>B.T a p.1 p.2
def basisDual(B:TraceBasis N ι):Matrix ι (Fin N×Fin N) ℂ:=
  fun a p=>2*B.T a p.2 p.1
def indexAdj(B:TraceBasis N ι)(X:M N):Matrix ι ι ℂ:=
  fun a b=>2*(B.T a*bracket X (B.T b)).trace

theorem actual_dual_embed (B:TraceBasis N ι):
    basisDual B*basisEmbed B=1:=by
  ext a b
  simp only [Matrix.mul_apply,basisDual,basisEmbed,Fintype.sum_prod_type]
  have E:(∑i:Fin N,∑j:Fin N,2*B.T a j i*B.T b i j)=2*(B.T a*B.T b).trace:=by
    rw [sum_comm]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum]
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro i _;ring
  rw [E,B.orthogonal,Matrix.one_apply]
  split_ifs <;>norm_num

theorem actual_embed_adjoint (h:0 < N)(B:TraceBasis N ι)(X:M N):
    insertion X*basisEmbed B=basisEmbed B*indexAdj B X:=by
  ext p b
  change (insertion X).mulVec (fun q=>B.T b q.1 q.2) p=_
  rw [actual_insertion]
  have E:=basis_resolution h B (bracket X (B.T b))
  rw [show project (bracket X (B.T b))=bracket X (B.T b) by
      simp [project,trace_bracket]] at E
  change bracket X (B.T b) p.1 p.2=_
  have F:=congrArg (fun A:M N=>A p.1 p.2) E
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at F
  rw [F,Matrix.mul_apply]
  apply sum_congr rfl;intro a _;unfold basisEmbed indexAdj;ring

theorem actual_embed_dual_column (h:0 < N)(B:TraceBasis N ι)(p q:Fin N×Fin N):
    (basisEmbed B*basisDual B) p q=(project (unit q.1 q.2)) p.1 p.2:=by
  have E:=basis_resolution h B (unit q.1 q.2)
  have F:=congrArg (fun A:M N=>A p.1 p.2) E
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,unit,Matrix.trace_mul_single,
    MulOpposite.op_one,one_smul] at F
  change (basisEmbed B*basisDual B) p q=project (Matrix.single q.1 q.2 (1:ℂ)) p.1 p.2
  rw [F,Matrix.mul_apply]
  apply sum_congr rfl;intro a _;unfold basisEmbed basisDual;ring

theorem unit_flat (q:Fin N×Fin N):
    (fun p:Fin N×Fin N=>unit q.1 q.2 p.1 p.2)=Pi.single q (1:ℂ):=by
  funext p
  by_cases E:p=q
  · subst p;simp [unit,Matrix.single_apply]
  · have H:¬q.1=p.1 ∨ ¬q.2=p.2:=by
      by_contra W
      push_neg at W
      exact E (Prod.ext W.1.symm W.2.symm)
    rcases H with A|A <;>simp [unit,Matrix.single_apply,E,A,Ne.symm A]

theorem actual_adjoint_factor (h:0 < N)(B:TraceBasis N ι)(X:M N):
    insertion X=basisEmbed B*indexAdj B X*basisDual B:=by
  rw [←actual_embed_adjoint h B,Matrix.mul_assoc]
  ext p q
  change insertion X p q=(insertion X).mulVec (fun r=>(basisEmbed B*basisDual B) r q) p
  simp_rw [actual_embed_dual_column h B]
  rw [actual_insertion]
  have H:bracket X (project (unit q.1 q.2))=bracket X (unit q.1 q.2):=by
    unfold project bracket
    simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
    abel
  change insertion X p q=bracket X (project (unit q.1 q.2)) p.1 p.2
  rw [H]
  have W:=actual_insertion X (unit q.1 q.2) p.1 p.2
  have Z:(fun r:Fin N×Fin N=>unit q.1 q.2 r.1 r.2)=Pi.single q (1:ℂ):=unit_flat q
  cases p
  rw [Z,Matrix.mulVec_single_one] at W
  exact W

def embedMat (B:TraceBasis N ι)(A:Matrix ι ι ℂ):K N:=basisEmbed B*A*basisDual B

theorem embedMat_mul (B:TraceBasis N ι)(A C:Matrix ι ι ℂ):
    embedMat B A*embedMat B C=embedMat B (A*C):=by
  unfold embedMat
  calc
    _=basisEmbed B*A*(basisDual B*basisEmbed B)*C*basisDual B:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [actual_dual_embed,Matrix.mul_one];simp only [Matrix.mul_assoc]

theorem embedMat_trace (B:TraceBasis N ι)(A:Matrix ι ι ℂ):
    (embedMat B A).trace=A.trace:=by
  unfold embedMat
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,actual_dual_embed,Matrix.one_mul]

theorem actual_six_trace (h:0 < N)(B:TraceBasis N ι)(A X Y C U V:M N):
    (insertion A*insertion X*insertion Y*insertion C*insertion U*insertion V).trace=
      (indexAdj B A*indexAdj B X*indexAdj B Y*indexAdj B C*indexAdj B U*indexAdj B V).trace:=by
  have H(Z:M N):insertion Z=embedMat B (indexAdj B Z):=actual_adjoint_factor h B Z
  simp only [H,embedMat_mul,embedMat_trace]

#print axioms actual_adjoint_factor
#print axioms actual_six_trace
end AdS5CFT4.Perturbative.SudakovColor
