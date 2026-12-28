import AdS5CFT4.Perturbative.SO6GaussOperator
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
/-! # Finite-rank contact contraction of the Gauss Casimir
The dual double-line basis E_ab,E_ba gives 2(NX−Tr(X)1), so the decoupled
U(1) is treated correctly at finite N. On traceless matrices and degree d,
the normally ordered square on a singlet is −2Nd times its observable;
the full generator square is zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6.Gauss
open Matrix MvPolynomial
open scoped BigOperators
variable {ι R:Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
set_option linter.unusedSimpArgs false
theorem unit_sum:(∑i:ι,unit i i:Mat ι R)=1:=by
  apply Matrix.ext;intro a b
  simp only [Matrix.sum_apply,unit,Matrix.single_apply,Matrix.one_apply]
  by_cases h:a=b
  · subst b;simp
  · rw [Finset.sum_eq_zero (fun i _=>if_neg (fun P=>h (P.1.symm.trans P.2))),if_neg h]
theorem unit_square:(∑a:ι,∑b:ι,(unit a b :Mat ι R)*unit b a)=Fintype.card ι • (1:Mat ι R):=by
  simp only [unit,Matrix.single_mul_single_same,one_mul,Finset.sum_const,Finset.card_univ,←Finset.smul_sum]
  exact congrArg (fun M:Mat ι R=>Fintype.card ι • M) unit_sum
theorem unit_sandwich (M:Mat ι R):(∑a:ι,∑b:ι,unit a b*M*unit b a)=M.trace • (1:Mat ι R):=by
  apply Matrix.ext;intro i j
  simp only [Matrix.sum_apply,unit,Matrix.single_mul_mul_single,one_mul,mul_one,Matrix.single_apply,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,trace,diag]
  by_cases E:i=j
  · subst j;simp
  · simp [show ∀a:ι,¬(a=i ∧ a=j) by intro a P;exact E (P.1.symm.trans P.2),E]
theorem algebra_casimir (M:Mat ι R):
    (∑a:ι,∑b:ι,(unit b a*(unit a b*M-M*unit a b)-(unit a b*M-M*unit a b)*unit b a))=
    (2:R) • (((Fintype.card ι:R) • M)-M.trace • (1:Mat ι R)):=by
  have first:(∑a:ι,∑b:ι,unit b a*unit a b*M)=(Fintype.card ι:R) • M:=by
    rw [Finset.sum_comm];simp_rw [←Finset.sum_mul];rw [unit_square,Matrix.smul_mul,one_mul];exact_mod_cast (rfl:(Fintype.card ι:R) • M=_)
  have last:(∑a:ι,∑b:ι,M*(unit a b*unit b a))=(Fintype.card ι:R) • M:=by
    simp_rw [←Finset.mul_sum];rw [unit_square,Matrix.mul_smul,mul_one];apply Matrix.ext;intro i j;simp [nsmul_eq_mul]
  have other:(∑a:ι,∑b:ι,unit b a*M*unit a b)=M.trace • (1:Mat ι R):=by rw [Finset.sum_comm];exact unit_sandwich _
  have expand (a b:ι):unit b a*(unit a b*M-M*unit a b)-(unit a b*M-M*unit a b)*unit b a=
      unit b a*unit a b*M-unit b a*M*unit a b-unit a b*M*unit b a+M*(unit a b*unit b a):=by noncomm_ring
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,first,last,unit_sandwich,other]
  rw [show (2:R)=1+1 by norm_num,add_smul,one_smul];abel
theorem lift_unit (a b:ι):lift (unit a b)= (unit a b:Mat ι (Q ι)):=by
  apply Matrix.ext;intro i j;simp [lift,unit,Matrix.single_apply]
def removed (i:Idx ι):Q ι:=(((Fintype.card ι:Q ι) • (field i.1 : Mat ι (Q ι))-(field (ι:=ι) i.1).trace • (1:Mat ι (Q ι))):Mat ι (Q ι)) i.2.1 i.2.2
theorem first_order_sum (p:Q ι):
    (∑a:ι,∑b:ι,contact (unit a b) (unit b a) p)=2*∑i:Idx ι,removed i*pderiv i p:=by
  unfold contact;simp only [lift_unit,bracket]
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset ι)) (t:=(Finset.univ:Finset (Idx ι)))]
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  simp_rw [←Finset.sum_mul]
  have C:=congrArg (fun M:Mat ι (Q ι)=> M i.2.1 i.2.2) (algebra_casimir (field i.1))
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at C
  rw [C];unfold removed;ring
theorem contracted_singlet (W:List (List (Fin 6))):
    (∑a:ι,∑b:ι,normal (unit a b) (unit b a) (multi W))=
    -(2*∑i:Idx ι,removed i*pderiv i (multi W)):=by
  simp only [singlet_contact,Finset.sum_neg_distrib,first_order_sum]
theorem traceless_evaluation (W:List (List (Fin 6))) (d:ℕ) (D:(multi W:Q ι).IsHomogeneous d)
    (φ:Q ι →+* ℂ) (T:∀s:Fin 6,φ (field s).trace=0):
    φ (∑a:ι,∑b:ι,normal (unit a b) (unit b a) (multi W))=
    -(2*(Fintype.card ι:ℂ)*d)*φ (multi W):=by
  have A (i:Idx ι):φ (removed i)=(Fintype.card ι:ℂ)*φ (X i):=by
    rcases i with ⟨s,a,b⟩;simp only [removed,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,map_natCast,T,zero_mul,sub_zero];rfl
  rw [contracted_singlet,map_neg,map_mul,map_ofNat,map_sum]
  simp only [map_mul,A,mul_assoc,←Finset.mul_sum]
  have E:=congrArg φ D.sum_X_mul_pderiv
  simp only [map_sum,map_mul,map_nsmul,nsmul_eq_mul] at E
  rw [E,map_natCast];ring
end AdS5CFT4.Perturbative.SO6.Gauss
#print axioms AdS5CFT4.Perturbative.SO6.Gauss.traceless_evaluation
