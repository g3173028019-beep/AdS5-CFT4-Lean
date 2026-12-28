import AdS5CFT4.Perturbative.SMTHarmonicContact

/-! Physical charge readout on the actual single-matrix
coordinate generator. Lowering the mode and acting with the
adjoint matrix commutator exactly realizes q_l=[a†_n,a_{n+l}].
This identifies the finite one-body matrix used for the true
normal-order proof with the original color current. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Finset Matrix MvPolynomial
open scoped Kronecker
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def lowered(K l:ℕ)(v:Fin (K+1)):Fin (K+1):=
  ⟨v.val-l,by omega⟩

theorem adColor_creation(K:ℕ)(u:Fin (K+1))(i j c d:ι):
    (∑a:ι,∑b:ι,C (adColor i j (a,b) (c,d))*X (u,a,b))=
      C (delta c j)*X (u,i,d)-C (delta d i)*X (u,c,j):=by
  by_cases H:c=j <;>by_cases G:d=i <;>
  simp [H,G,adColor,map_sub,map_mul,delta,apply_ite C,ite_mul,mul_ite,sub_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.sum_ite_eq',mul_assoc]

theorem physical_current_creation(K l:ℕ)(v:Fin (K+1))(i j c d:ι):
    current K l i j (X (v,c,d))=
      if l≤v.val then
        C (delta c j)*X (lowered K l v,i,d)-C (delta d i)*X (lowered K l v,c,j)
      else 0:=by
  unfold current
  rw [lift1_on_X,Fintype.sum_prod_type]
  have E(u:Fin (K+1)):
      (∑ab:ι×ι,C (chargeCoeff K l i j (u,ab) (v,(c,d)))*X (u,ab))=
        if v.val=u.val+l then
          C (delta c j)*X (u,i,d)-C (delta d i)*X (u,c,j) else 0:=by
    by_cases h:v.val=u.val+l
    · simp [chargeCoeff,Matrix.kronecker_apply,modeShift,h,Fintype.sum_prod_type,adColor_creation]
    · simp [chargeCoeff,Matrix.kronecker_apply,modeShift,h]
  simp_rw [E]
  by_cases h:l≤v.val
  · rw [if_pos h,Finset.sum_eq_single (lowered K l v)]
    · have W:v.val=(lowered K l v).val+l:=by dsimp [lowered];omega
      rw [if_pos W]
    · intro u _ H
      have Q:v.val≠u.val+l:=by
        intro A
        apply H
        apply Fin.ext
        simp [lowered];omega
      simp [Q]
    · simp
  · simp [h,show ∀u:Fin (K+1),v.val≠u.val+l by intro u;omega]

theorem current_as_color_bracket(K l:ℕ)(i j:ι)(p:P (ModeColor K ι)):
    current K l i j p=∑v:Fin (K+1),∑c:ι,∑d:ι,
      (if l≤v.val then
        C (delta c j)*X (lowered K l v,i,d)-C (delta d i)*X (lowered K l v,c,j)
      else 0)*pderiv (v,c,d) p:=by
  unfold current
  rw [lift1_from_columns,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  change current K l i j (X (v,c,d))*pderiv (v,c,d) p=_
  rw [physical_current_creation]

/-- U(1) trace creation in every mode is killed by the finite
color current, rather than assumed absent. -/
theorem actual_center_decoupling(K l:ℕ)(i j:ι)(v:Fin (K+1)):
    current K l i j (traceCreation (ι:=ι) K v)=0:=by
  have A(q r:P (ModeColor K ι)):current K l i j (q+r)=current K l i j q+current K l i j r:=by
    simp [current,lift1,map_add,mul_add,Finset.sum_add_distrib]
  have Z:current K l i j 0=0:=by simp [current,lift1]
  have L(S:Finset ι):current K l i j (∑k∈S,X (v,k,k))=∑k∈S,current K l i j (X (v,k,k)):=by
    induction S using Finset.induction with
    | empty=>simp [Z]
    | insert k S hk H=>simp [hk,A,H]
  unfold traceCreation
  rw [L]
  simp_rw [physical_current_creation]
  by_cases h:l≤v.val
  · simp [h,delta,ite_mul,mul_ite,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.sum_ite_eq']
  · simp [h]

#print axioms physical_current_creation
#print axioms current_as_color_bracket
#print axioms actual_center_decoupling
end AdS5CFT4.Perturbative.SMT
