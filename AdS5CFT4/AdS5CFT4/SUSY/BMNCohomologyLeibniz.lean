import AdS5CFT4.SUSY.BMNCohomologyDifferential
import Mathlib.Algebra.MonoidAlgebra.Module
/-! The signed Leibniz law on the actual polynomial/exterior product.
The f-exponent convolution is ordinary even polynomial multiplication;
grades come from the actual exterior involution. Hence the previously
checked nilpotent operator really is the odd letter differential on
every composite, not just a list of generators with Q²=0. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology
def parityE:E→ₐ[R]E:=CliffordAlgebra.involute
lemma parity_ι(v:Odd):parityE (ExteriorAlgebra.ι R v)= -ExteriorAlgebra.ι R v:=
 CliffordAlgebra.involute_ι v
lemma K_ι(v:Odd)(e:E):Koszul (ExteriorAlgebra.ι R v*e)=
 qcov v • e-ExteriorAlgebra.ι R v*Koszul e:=CliffordAlgebra.contractLeft_ι_mul _ _ _
theorem Koszul_mul(e z:E):Koszul (e*z)=Koszul e*z+parityE e*Koszul z:=by
 induction e using CliffordAlgebra.left_induction with
 | algebraMap r=>
  rw [Koszul_coeff,zero_mul,zero_add,parityE.commutes]
  exact CliffordAlgebra.contractLeft_algebraMap_mul _ _ _
 | add u v hu hv=>
  simp only [add_mul,map_add,hu,hv]
  abel
 | ι_mul e v he=>
  change Koszul ((ExteriorAlgebra.ι R v*e)*z)=
    Koszul (ExteriorAlgebra.ι R v*e)*z+parityE (ExteriorAlgebra.ι R v*e)*Koszul z
  rw [mul_assoc,K_ι,K_ι,he,map_mul,parity_ι,←smul_mul_assoc]
  noncomm_ring
lemma odd_move(v:Odd)(e:E):ExteriorAlgebra.ι R v*e=parityE e*ExteriorAlgebra.ι R v:=by
 induction e using CliffordAlgebra.left_induction with
 | algebraMap r=>
  rw [parityE.commutes]
  exact (Algebra.commutes r _).symm
 | add a b ha hb=>rw [mul_add,map_add,add_mul,ha,hb]
 | ι_mul e u he=>
  change ExteriorAlgebra.ι R v*(ExteriorAlgebra.ι R u*e)=
   parityE (ExteriorAlgebra.ι R u*e)*ExteriorAlgebra.ι R v
  rw [←mul_assoc,
   show ExteriorAlgebra.ι R v*ExteriorAlgebra.ι R u= -(ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v) from
     eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
   neg_mul,mul_assoc,he,map_mul,parity_ι,neg_mul,←mul_assoc]
  noncomm_ring
lemma wedge_mul_left(c:I)(e z:E):wedge c (e*z)=wedge c e*z:=by
 change ExteriorAlgebra.ι R (fvec c)*(e*z)=(ExteriorAlgebra.ι R (fvec c)*e)*z
 rw [mul_assoc]
lemma wedge_mul_right(c:I)(e z:E):wedge c (e*z)=parityE e*wedge c z:=by
 change ExteriorAlgebra.ι R (fvec c)*(e*z)=parityE e*(ExteriorAlgebra.ι R (fvec c)*z)
 rw [←mul_assoc,odd_move,mul_assoc]

abbrev Poly:=AddMonoidAlgebra E Exp
def prod(a b:A):A:=((⟨a⟩:Poly)*(⟨b⟩:Poly)).coeff
def parity:EndA:=Finsupp.lsum R (fun m=>(Finsupp.lsingle m).comp parityE.toLinearMap)
lemma parity_single(m:Exp)(e:E):parity (Finsupp.single m e)=Finsupp.single m (parityE e):=by
 rw [parity,Finsupp.lsum_single];rfl
lemma prod_single(m n:Exp)(e z:E):
 prod (Finsupp.single m e) (Finsupp.single n z)=Finsupp.single (m+n) (e*z):=
 congrArg AddMonoidAlgebra.coeff (AddMonoidAlgebra.single_mul_single m n e z)
lemma prod_add_left(a b z:A):prod (a+b) z=prod a z+prod b z:=
 congrArg AddMonoidAlgebra.coeff (add_mul (⟨a⟩:Poly) ⟨b⟩ ⟨z⟩)
lemma prod_add_right(a b z:A):prod a (b+z)=prod a b+prod a z:=
 congrArg AddMonoidAlgebra.coeff (mul_add (⟨a⟩:Poly) ⟨b⟩ ⟨z⟩)
lemma prod_zero_left(a:A):prod 0 a=0:=congrArg AddMonoidAlgebra.coeff (zero_mul (⟨a⟩:Poly))
lemma prod_zero_right(a:A):prod a 0=0:=congrArg AddMonoidAlgebra.coeff (mul_zero (⟨a⟩:Poly))
lemma prod_smul_left(r:R)(a b:A):prod (r • a) b=r • prod a b:=
 congrArg AddMonoidAlgebra.coeff (smul_mul_assoc r (⟨a⟩:Poly) (⟨b⟩:Poly))
lemma prod_smul_right(r:R)(a b:A):prod a (r • b)=r • prod a b:=
 congrArg AddMonoidAlgebra.coeff (mul_smul_comm r (⟨a⟩:Poly) (⟨b⟩:Poly))
lemma drop_add_left(c:I)(m n:Exp)(h:0<m c):drop c (m+n)=drop c m+n:=by
 ext j
 simp only [drop,Finsupp.tsub_apply,Finsupp.add_apply]
 by_cases hj:j=c
 · subst j;simp;omega
 · simp [Finsupp.single_eq_of_ne hj]
lemma drop_add_right(c:I)(m n:Exp)(h:0<n c):drop c (m+n)=m+drop c n:=by
 rw [add_comm m n,drop_add_left c n m h,add_comm]
lemma P_prod_single(m n:Exp)(e z:E):
 P (prod (Finsupp.single m e) (Finsupp.single n z))=
 prod (P (Finsupp.single m e)) (Finsupp.single n z)+
 prod (parity (Finsupp.single m e)) (P (Finsupp.single n z)):=by
 rw [prod_single,P_single,P_single,parity_single,P_single,prod_single,prod_single,Koszul_mul,Finsupp.single_add]
lemma F_prod_single(c:I)(m n:Exp)(e z:E):
 F c (prod (Finsupp.single m e) (Finsupp.single n z))=
 prod (F c (Finsupp.single m e)) (Finsupp.single n z)+
 prod (parity (Finsupp.single m e)) (F c (Finsupp.single n z)):=by
 rw [prod_single,F_single,F_single,F_single,parity_single,prod_smul_left,prod_smul_right,prod_single,prod_single,
  Finsupp.add_apply,Nat.cast_add,add_smul,←wedge_mul_left,←wedge_mul_right]
 congr 1
 · by_cases hm:0<m c
   · rw [drop_add_left c m n hm]
   · have h:m c=0:=by omega
     rw [h,Nat.cast_zero,zero_smul,zero_smul]
 · by_cases hn:0<n c
   · rw [drop_add_right c m n hn]
   · have h:n c=0:=by omega
     rw [h,Nat.cast_zero,zero_smul,zero_smul]
theorem Q_prod_single(m n:Exp)(e z:E):
 Q (prod (Finsupp.single m e) (Finsupp.single n z))=
 prod (Q (Finsupp.single m e)) (Finsupp.single n z)+
 prod (parity (Finsupp.single m e)) (Q (Finsupp.single n z)):=by
 simp only [Q,LinearMap.add_apply,prod_add_left,prod_add_right,P_prod_single,F_prod_single]
 abel
theorem signed_Leibniz(a b:A):Q (prod a b)=prod (Q a) b+prod (parity a) (Q b):=by
 induction a using Finsupp.induction_linear with
 | zero=>simp [prod_zero_left]
 | add a z ha hz=>simp only [prod_add_left,map_add,ha,hz];abel
 | single m e=>
  induction b using Finsupp.induction_linear with
  | zero=>simp [prod_zero_right]
  | add b z hb hz=>simp only [prod_add_right,map_add,hb,hz];abel
  | single n z=>exact Q_prod_single m n e z
#print axioms Koszul_mul
#print axioms odd_move
#print axioms signed_Leibniz
end AdS5CFT4.SUSY.BMNCohomology
