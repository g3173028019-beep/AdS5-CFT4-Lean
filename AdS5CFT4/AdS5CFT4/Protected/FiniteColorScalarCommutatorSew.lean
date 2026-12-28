import AdS5CFT4.Protected.FiniteColorPlanarHermitian
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Matrix
open AdS5CFT4.SUSY.SL2Finite (Ix Mat E br d E_trans color)
open scoped Classical BigOperators
variable {N:ℕ}
def scalarBrCoeff(r s:Ix N)(i j:Fin N):ℂ:=br (E r:Mat N ℂ) (E s) i j
lemma scalar_trace_br_first(A B C:Mat N ℂ):trace (br A B*C)=trace (A*br B C):=by
 unfold br
 simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_assoc]
 rw [Matrix.trace_mul_comm B (A*C),Matrix.mul_assoc]
lemma scalar_trace_jacobi(A B C D:Mat N ℂ):trace (br A B*br C D)=trace (br A C*br B D)-trace (br B C*br A D):=by
 rw [Matrix.trace_mul_comm (br B C) (br A D),scalar_trace_br_first A B,scalar_trace_br_first A C,scalar_trace_br_first A D,←Matrix.trace_sub,←mul_sub]
 congr 2;unfold br;noncomm_ring
theorem actual_scalar_color_bracket(r s p q:Ix N):color r s p q-color s r p q=-(∑i:Fin N,∑j:Fin N,scalarBrCoeff r s i j*scalarBrCoeff p q i j):=by
 unfold color
 rw [←scalar_trace_jacobi]
 have T:br (E (d p):Mat N ℂ) (E (d q))=-(br (E p:Mat N ℂ) (E q)).transpose:=by
   unfold br
   rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,E_trans,E_trans]
   abel
 rw [T,Matrix.mul_neg,Matrix.trace_neg]
 simp [scalarBrCoeff,Matrix.trace,Matrix.mul_apply]
lemma scalar_unit_product(r s:Ix N)(i j:Fin N):((E r*E s:Mat N ℂ)) i j=(if r.1=i∧r.2=s.1∧s.2=j then 1 else 0):=by
 rcases r with ⟨a,b⟩;rcases s with ⟨c,d⟩
 change (Matrix.single a b (1:ℂ)*Matrix.single c d 1:Mat N ℂ) i j=_
 by_cases H:b=c
 · subst c;rw [Matrix.single_mul_single_same,one_mul];simp [Matrix.single,eq_comm]
 · rw [Matrix.single_mul_single_of_ne _ _ _ _ H];simp [H]
lemma scalar_unit_sew {V:Type*}[AddCommGroup V][Module ℂ V](w:Ix N→Ix N→V)(i j:Fin N):
 (∑r:Ix N,∑s:Ix N,((E r*E s:Mat N ℂ)) i j • w r s)=∑k:Fin N,w (i,k) (k,j):=by
 simp_rw [scalar_unit_product,ite_smul,one_smul,zero_smul]
 rw [Fintype.sum_prod_type]
 have R(a b:Fin N):(∑s:Ix N,if a=i∧b=s.1∧s.2=j then w (a,b) s else 0)=if a=i then w (a,b) (b,j) else 0:=by
   by_cases h:a=i
   · subst a;rw [sum_eq_single (b,j)]
     · simp
     · intro s _ hs
       have F:¬(i=i∧b=s.1∧s.2=j):=by rintro ⟨_,U,V'⟩;exact hs (Prod.ext U.symm V')
       rw [if_neg F]
     · simp
   · simp [h]
 simp_rw [R]
 rw [sum_eq_single i]
 · simp
 · intro a _ h;simp [h]
 · simp
theorem actual_scalar_bracket_sew {V:Type*}[AddCommGroup V][Module ℂ V](w:Ix N→Ix N→V)(i j:Fin N):
 (∑r:Ix N,∑s:Ix N,scalarBrCoeff r s i j • w r s)=∑k:Fin N,(w (i,k) (k,j)-w (k,j) (i,k)):=by
 simp only [scalarBrCoeff,br,Matrix.sub_apply,sub_smul,sum_sub_distrib]
 rw [scalar_unit_sew]
 congr 1
 rw [sum_comm]
 exact scalar_unit_sew (fun r s=>w s r) i j
#print axioms actual_scalar_color_bracket
#print axioms actual_scalar_bracket_sew
end AdS5CFT4.Protected.MultiFlavorJM
