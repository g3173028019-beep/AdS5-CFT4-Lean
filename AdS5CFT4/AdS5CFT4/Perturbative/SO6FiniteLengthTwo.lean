import AdS5CFT4.Perturbative.SO6GaussCasimir
/-! # Finite-N length-two real SO(6) operator (reconstructed)
For the conventional normal-ordered two-commutator scalar one-loop vertex
in the commutator-square form, derive its second derivatives at fixed color
rank before imposing tracelessness. The first antisymmetric derivative
commutator vanishes on every two-letter trace, whereas the mixed
field/derivative commutator survives and removes precisely the U(1) trace.
The overall 4d loop coefficient gYM²/(16π²) and the normal-ordered scalar
vertex are physical perturbative inputs, not consequences of free algebra. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6.Gauss
open Matrix MvPolynomial
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def pcolor (b:Fin 6) (i j:ι) (f:Q ι):Q ι:=pderiv (b,j,i) f
def dMatrix (b:Fin 6) (i j:ι) (M:Mat ι (Q ι)):Mat ι (Q ι):=fun a c=>pcolor b i j (M a c)
theorem dMatrix_mul (b:Fin 6) (i j:ι) (M N:Mat ι (Q ι)):
    dMatrix b i j (M*N)=dMatrix b i j M*N+M*dMatrix b i j N:=by
  ext a c;simp only [dMatrix,pcolor,Matrix.mul_apply,map_sum,pderiv_mul,Finset.sum_add_distrib,Matrix.add_apply]
theorem dMatrix_trace (b:Fin 6) (i j:ι) (M:Mat ι (Q ι)):pcolor b i j M.trace=(dMatrix b i j M).trace:=by simp [pcolor,dMatrix,Matrix.trace]
theorem dMatrix_field (b s:Fin 6) (i j:ι):
    dMatrix b i j (field s)=if b=s then (unit j i:Mat ι (Q ι)) else 0:=by
  ext a c
  by_cases B:b=s
  · subst s;by_cases H:a=j∧c=i
    · rcases H with ⟨rfl,rfl⟩;simp [dMatrix,pcolor,field,unit]
    · have Q:(b,a,c)≠(b,j,i):=by simp [Prod.mk.injEq,H]
      simp [dMatrix,pcolor,field,pderiv_X_of_ne Q,unit,Matrix.single_apply,show ¬(j=a∧i=c) by tauto]
  · have Q:(s,a,c)≠(b,j,i):=by simp [Prod.mk.injEq,Ne.symm B]
    simp [dMatrix,pcolor,field,pderiv_X_of_ne Q,B]
theorem first_partial (b s t:Fin 6) (i j:ι):
    pcolor b i j (tr [s,t])=(if b=s then field t i j else 0)+(if b=t then field s i j else 0):=by
  have T:(tr [s,t]:Q ι)=((field s*field t:Mat ι (Q ι)).trace):=by simp [tr,word]
  rw [T,dMatrix_trace,dMatrix_mul,dMatrix_field,dMatrix_field,Matrix.trace_add]
  have U:(((if b=s then unit j i else 0):Mat ι (Q ι))*field t).trace=if b=s then field t i j else 0:=by
    by_cases B:b=s
    · rw [if_pos B,if_pos B];simp [unit,Matrix.trace_single_mul]
    · rw [if_neg B,if_neg B,zero_mul,Matrix.trace_zero]
  have V:(field s*((if b=t then unit j i else 0):Mat ι (Q ι))).trace=if b=t then field s i j else 0:=by
    by_cases B:b=t
    · rw [if_pos B,if_pos B];simp [unit,Matrix.trace_mul_single]
    · rw [if_neg B,if_neg B,mul_zero,Matrix.trace_zero]
  rw [U,V]
theorem dentry (b s:Fin 6) (i j k l:ι):
    pcolor b i j (field s k l)=if s=b∧k=j∧l=i then 1 else 0:=by
  by_cases H:s=b∧k=j∧l=i
  · rcases H with ⟨rfl,rfl,rfl⟩;simp [pcolor,field]
  · have Q:(s,k,l)≠(b,j,i):=by simp [Prod.mk.injEq,H]
    simp [pcolor,field,pderiv_X_of_ne Q,H]
theorem pcolor_add (a:Fin 6) (i j:ι) (u v:Q ι):pcolor a i j (u+v)=pcolor a i j u+pcolor a i j v:=by simp [pcolor]
theorem pcolor_zero (a:Fin 6) (i j:ι):pcolor a i j (0:Q ι)=0:=by simp [pcolor]
theorem second_partial (a b s t:Fin 6) (i j k l:ι):
    pcolor a i j (pcolor b k l (tr [s,t]))=
      (if b=s ∧ t=a ∧ k=j ∧ l=i then 1 else 0)+
      (if b=t ∧ s=a ∧ k=j ∧ l=i then 1 else 0):=by
  rw [first_partial,pcolor_add]
  have A:pcolor a i j (if b=s then field t k l else 0)=
      if b=s∧t=a∧k=j∧l=i then (1:Q ι) else 0:=by
    by_cases B:b=s
    · rw [if_pos B,dentry];simp only [B,true_and]
    · rw [if_neg B,pcolor_zero];simp only [B,false_and,ite_false]
  have J:pcolor a i j (if b=t then field s k l else 0)=
      if b=t∧s=a∧k=j∧l=i then (1:Q ι) else 0:=by
    by_cases B:b=t
    · rw [if_pos B,dentry];simp only [B,true_and]
    · rw [if_neg B,pcolor_zero];simp only [B,false_and,ite_false]
  rw [A,J]
def antisymDerivative (a b:Fin 6) (i j:ι) (f:Q ι):Q ι:=
    ∑k:ι,(pcolor a i k (pcolor b k j f)-pcolor b i k (pcolor a k j f))
theorem antisym_length_two (a b s t:Fin 6) (i j:ι):
    antisymDerivative a b i j (tr [s,t])=0:=by
  unfold antisymDerivative
  apply Finset.sum_eq_zero;intro k _
  rw [second_partial,second_partial]
  have A:(b=s∧t=a∧k=k∧j=i) ↔ (a=t∧s=b∧k=k∧j=i):=by tauto
  have B:(b=t∧s=a∧k=k∧j=i) ↔ (a=s∧t=b∧k=k∧j=i):=by tauto
  rw [if_congr A rfl rfl,if_congr B rfl rfl]
  ring
def dA (q:Fin 6) (A:Mat ι ℂ):Mat ι (Q ι):=bracket (lift A) (field q)
def mixedNormal (q b:Fin 6) (f:Q ι):Q ι:=
    ∑a:ι,∑c:ι,∑i:ι,∑j:ι,∑k:ι,∑l:ι,
      dA q (unit a c) i j*dA q (unit c a) k l*pderiv (b,k,l) (pderiv (b,i,j) f)
theorem mixed_length_two (q b s t:Fin 6):
    mixedNormal q b (tr [s,t])=
      if b=s ∧ b=t then 2*∑a:ι,∑c:ι,(dA q (unit a c)*dA q (unit c a)).trace else 0:=by
  have D (i j k l:ι):pderiv (b,k,l) (pderiv (b,i,j) (tr [s,t]))=
      if b=s ∧ b=t ∧ k=j ∧ l=i then (2:Q ι) else 0:=by
    change pcolor b l k (pcolor b j i (tr [s,t]))=_
    rw [second_partial]
    have A:(b=s∧t=b∧j=k∧i=l) ↔ (b=s∧b=t∧k=j∧l=i):=by tauto
    have B:(b=t∧s=b∧j=k∧i=l) ↔ (b=s∧b=t∧k=j∧l=i):=by tauto
    rw [if_congr A rfl rfl,if_congr B rfl rfl]
    split <;>norm_num
  simp only [mixedNormal,D]
  by_cases E:b=s∧b=t
  · have step (a c i j:ι):(∑k:ι,∑l:ι,dA q (unit a c) i j*dA q (unit c a) k l*(if b=s∧b=t∧k=j∧l=i then (2:Q ι) else 0))=
        2*(dA q (unit a c) i j*dA q (unit c a) j i):=by
      rw [Finset.sum_eq_single j]
      · have J:s=t:=E.1.symm.trans E.2
        simp [E.1,E.2,J,mul_ite,mul_comm _ (2:Q ι)]
      · intro k _ K;simp [K]
      · simp
    simp_rw [step]
    rw [if_pos E];simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum]
  · simp [show ∀k j l i:ι,¬(b=s∧b=t∧k=j∧l=i) by intro k j l i A;exact E ⟨A.1,A.2.1⟩,E]
theorem color_commutator (q:Fin 6):
    (∑a:ι,∑c:ι,(dA q (unit a c)*dA q (unit c a)).trace)=
    2*((field q).trace^2-(Fintype.card ι:Q ι)*((field q*field q:Mat ι (Q ι))).trace):=by
  have C (a c:ι):(dA q (unit a c)*dA q (unit c a)).trace=
      -((field q)*(unit c a*(unit a c*field q-field q*unit a c)-(unit a c*field q-field q*unit a c)*unit c a)).trace:=by
    unfold dA;rw [lift_unit,lift_unit]
    let M:Mat ι (Q ι):=unit a c*field q-field q*unit a c
    change (M*(unit c a*field q-field q*unit c a)).trace= -((field q)*(unit c a*M-M*unit c a)).trace
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub]
    have U:=Matrix.trace_mul_comm (M*unit c a) (field q)
    have V:=Matrix.trace_mul_comm M (field q*unit c a)
    simp only [Matrix.mul_assoc] at U V ⊢
    linear_combination U-V
  simp_rw [C,Finset.sum_neg_distrib]
  simp_rw [←Matrix.trace_sum,←Matrix.mul_sum]
  rw [algebra_casimir]
  simp [Matrix.mul_smul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_smul,Matrix.mul_one,smul_eq_mul];ring
def scalarLengthTwoOperator (f:Q ι):Q ι:=-(MvPolynomial.C (1/2:ℂ))*∑q:Fin 6,∑b:Fin 6,mixedNormal q b f
theorem scalar_length_two (s t:Fin 6):
    scalarLengthTwoOperator (tr [s,t])=
      if s=t then 2*∑q:Fin 6,((Fintype.card ι:Q ι)*tr [q,q]-(field q).trace^2) else 0:=by
  unfold scalarLengthTwoOperator
  simp only [mixed_length_two,color_commutator]
  by_cases E:s=t
  · subst t
    simp only [and_self,ite_true,Finset.sum_ite_eq',Finset.mem_univ]
    simp only [Finset.mul_sum];simp only [tr,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    apply Finset.sum_congr rfl;intro q _
    have H:(MvPolynomial.C (1/2:ℂ):Q ι)*2=1:=by rw [←map_ofNat (MvPolynomial.C:ℂ→+*Q ι) 2,←map_mul];norm_num
    linear_combination 2*((Fintype.card ι:Q ι)*((field q*field q:Mat ι (Q ι))).trace-(field q).trace^2)*H
  · simp [show ∀b:Fin 6,¬(b=s∧b=t) by intro b H;exact E (H.1.symm.trans H.2),E]
theorem konishi_actual_finite_color (φ:Q ι→+*ℂ) (H:∀q:Fin 6,φ (field q).trace=0):
    φ (∑s:Fin 6,scalarLengthTwoOperator (tr [s,s]))=
      12*(Fintype.card ι:ℂ)*φ (∑s:Fin 6,tr [s,s]) :=by
  simp only [scalar_length_two,ite_true,map_sum,map_mul,map_sub,map_pow,H,zero_pow (by decide:2≠0),sub_zero,map_natCast,map_ofNat,←Finset.mul_sum]
  simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul];ring
end AdS5CFT4.Perturbative.SO6.Gauss
#print axioms AdS5CFT4.Perturbative.SO6.Gauss.konishi_actual_finite_color
