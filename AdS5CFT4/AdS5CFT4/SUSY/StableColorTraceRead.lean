import AdS5CFT4.SUSY.StableColorGL
import AdS5CFT4.SUSY.FullMixedSUPermAction
/-! Stable complex color-invariant mixed tensors give literal
multi-traces after actual graded Fock synthesis, including
individually trace-free projection. No assertion is made that
every Gauss-invariant Fock state already has an invariant tensor
lift: that is a separate equivariant quotient problem. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open FullMixed Matrix Finset
open scoped Classical BigOperators

def tensorRead {K L N m:ℕ} {W:Type*} [AddCommGroup W] [Module ℂ W]
    (F:Word K L N→W) (a:Fin (m+2)→Label K L) : ColorTensor N (m+2)→ₗ[ℂ]W where
  toFun T:=∑x:ColorWord N (m+2),∑y:ColorWord N (m+2),T x y • F (List.ofFn (fun i=>(a i,x i,y i)))
  map_add' T U:=by simp [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' z T:=by
    simp only [Matrix.smul_apply,RingHom.id_apply,smul_smul,smul_eq_mul,smul_sum]

theorem permutation_trace_read {K L N m:ℕ} {W:Type*} [AddCommGroup W] [Module ℂ W]
    (F:Word K L N→W) (a:Fin (m+2)→Label K L) (π:Equiv.Perm (Fin (m+2))) :
    tensorRead F a (permMatrix (N:=N) π)=traceRead F a π.symm := by
  change (∑x:ColorWord N (m+2),∑y:ColorWord N (m+2),
      (if x=y∘π then (1:ℂ) else 0) • F (List.ofFn (fun i=>(a i,x i,y i))))=_
  rw [sum_comm]
  simp only [ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,if_true]
  change (∑y:ColorWord N (m+2),F (List.ofFn (fun i=>(a i,y (π i),y i))))=_
  have H (y:ColorWord N (m+2)):F (List.ofFn (fun i=>(a i,y (π i),y i)))=
      F (List.ofFn (fun i=>(a i,colorReindex π y i,colorReindex π y (π.symm i)))) := by
    congr 1
    apply congrArg List.ofFn
    funext i
    simp [colorReindex]
  simp_rw [H]
  exact Equiv.sum_comp (colorReindex (N:=N) π) (fun c=>F (List.ofFn (fun i=>(a i,c i,c (π.symm i)))))

theorem stable_invariant_projected_traces {K L N m:ℕ} (h:m+2≤N)
    (a:Fin (m+2)→Label K L) (T:ColorTensor N (m+2)) (P:centralizesGL T) :
    tensorRead (suWordState (K:=K) (L:=L) (N:=N)) a T=
      ∑π:Equiv.Perm (Fin (m+2)),seedCoeff h T π • suPermTrace a π.symm := by
  conv_lhs=>rw [stable_GL_centralizer h T P]
  simp only [map_sum,map_smul,permutation_trace_read]

theorem stable_invariant_raw_traces {K L N m:ℕ} (h:m+2≤N)
    (a:Fin (m+2)→Label K L) (T:ColorTensor N (m+2)) (P:centralizesGL T) :
    tensorRead (wordState (K:=K) (L:=L) (N:=N)) a T=
      ∑π:Equiv.Perm (Fin (m+2)),seedCoeff h T π • permTrace a π.symm := by
  conv_lhs=>rw [stable_GL_centralizer h T P]
  simp only [map_sum,map_smul,permutation_trace_read]
  rfl

#print axioms permutation_trace_read
#print axioms stable_invariant_projected_traces
#print axioms stable_invariant_raw_traces
end AdS5CFT4.SUSY.StableColor
