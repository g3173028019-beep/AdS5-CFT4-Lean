import AdS5CFT4.SUSY.ProjectiveCasimirCentral
import AdS5CFT4.SUSY.ProjectiveCasimirWeight

/-! Actual primitive centrality implies the same projective
quadratic eigenvalue on every descendant of a supplied primary.
This is not a claim that every interacting primary or its local
superfield exists. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.ProjectiveCasimir
open Matrix BigOperators
variable {V:Type*}[AddCommGroup V][Module ℂ V]
variable (R:FullRep V)
theorem central_on_traceless(X:Mat)(h:supertrace X=0):
 R.op X*casimir R.toRep=casimir R.toRep*R.op X:=by
 have E:(∑i:I,∑j:I,X i j • A R i j)=R.op X:=by
  simpa only [A,T,map_sum,map_smul] using congrArg R.op (projected_units X h)
 rw [←E]
 simp_rw [Finset.sum_mul,Finset.mul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,central_on_units R]
lemma eigen_step(X:Mat)(h:supertrace X=0)(v:V)(c:ℂ)
 (hv:casimir R.toRep v=c • v):casimir R.toRep (R.op X v)=c • R.op X v:=by
 have E:=congrArg (fun A:End V=>A v) (central_on_traceless R X h).symm
 simp only [Module.End.mul_apply] at E
 rw [E,hv,map_smul]
def descendants:List Mat→V→V
 | [],v=>v
 | X::xs,v=>R.op X (descendants xs v)
lemma descendant_eigen(v:V)(c:ℂ)(hv:casimir R.toRep v=c • v)
 (xs:List Mat)(h:∀X∈xs,supertrace X=0):
 casimir R.toRep (descendants R xs v)=c • descendants R xs v:=by
 induction xs with
 | nil=>exact hv
 | cons X xs IH=>
   exact eigen_step R X (h X (by simp)) (descendants R xs v) c
    (IH (fun Y Hy=>h Y (by simp [Hy])))
/-- Finite descendant words from a physical highest state. -/
theorem actual_multiplet(v:V)(lam:I→ℂ)(p:Highest R.toRep v lam)
 (xs:List Mat)(h:∀X∈xs,supertrace X=0):
 casimir R.toRep (descendants R xs v)=highestEigen lam • descendants R xs v:=
 descendant_eigen R v _ (casimir_highest p) xs h
#print axioms central_on_traceless
#print axioms actual_multiplet
end AdS5CFT4.SUSY.Super.ProjectiveCasimir
