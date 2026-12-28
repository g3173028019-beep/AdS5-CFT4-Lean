import AdS5CFT4.SUSY.BMNGenericDifferential
import Mathlib.Algebra.MonoidAlgebra.Module
/-! Generalize the old concrete SU(2) graded derivation
proof to the true exterior/convolution algebra for arbitrary
finite color. This ensures all composite polynomial operators
obey the odd Leibniz law, not just elementary letter values. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNGeneric
open Finset
open scoped Classical BigOperators
variable {R C V:Type*} [CommRing R] [Fintype C] [DecidableEq C] [AddCommGroup V] [Module R V]

def parityE:E R V→ₐ[R]E R V:=CliffordAlgebra.involute
lemma parity_ι (v:V):parityE (ExteriorAlgebra.ι R v)=-ExteriorAlgebra.ι R v:=
  CliffordAlgebra.involute_ι v
theorem K_mul (q:Module.Dual R V) (e z:E R V):
    K q (e*z)=K q e*z+parityE e*K q z:=by
  induction e using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have E:K q (algebraMap R (E R V) r)=0:=CliffordAlgebra.contractLeft_algebraMap _ _ _
    rw [E,zero_mul,zero_add,parityE.commutes]
    exact CliffordAlgebra.contractLeft_algebraMap_mul _ _ _
  | add u v hu hv=>
    simp only [add_mul,map_add,hu,hv]
    abel
  | ι_mul e v he=>
    have U(a:V)(b:E R V):K q (ExteriorAlgebra.ι R a*b)=q a • b-ExteriorAlgebra.ι R a*K q b:=
      CliffordAlgebra.contractLeft_ι_mul _ _ _
    change K q ((ExteriorAlgebra.ι R v*e)*z)=K q (ExteriorAlgebra.ι R v*e)*z+
      parityE (ExteriorAlgebra.ι R v*e)*K q z
    rw [mul_assoc,U,U,he,map_mul,parity_ι,←smul_mul_assoc]
    noncomm_ring

lemma wedge_comm_parity (v:V) (e:E R V):
    ExteriorAlgebra.ι R v*e=parityE e*ExteriorAlgebra.ι R v:=by
  induction e using CliffordAlgebra.left_induction with
  | algebraMap r => rw [parityE.commutes]; exact (Algebra.commutes r _).symm
  | add a b ha hb =>rw [mul_add,map_add,add_mul,ha,hb]
  | ι_mul e u he =>
    change ExteriorAlgebra.ι R v*(ExteriorAlgebra.ι R u*e)=parityE (ExteriorAlgebra.ι R u*e)*ExteriorAlgebra.ι R v
    rw [←mul_assoc,show ExteriorAlgebra.ι R v*ExteriorAlgebra.ι R u= -(ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v)
      from eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
      neg_mul,mul_assoc,he,map_mul,parity_ι,neg_mul,←mul_assoc]
    noncomm_ring

lemma W_mul_left (v:V) (e z:E R V):W v (e*z)=W v e*z:=by
  change ExteriorAlgebra.ι R v*(e*z)=(ExteriorAlgebra.ι R v*e)*z
  rw [mul_assoc]
lemma W_mul_right (v:V) (e z:E R V):W v (e*z)=parityE e*W v z:=by
  change ExteriorAlgebra.ι R v*(e*z)=parityE e*(ExteriorAlgebra.ι R v*z)
  rw [←mul_assoc,wedge_comm_parity,mul_assoc]
abbrev Poly (R C V:Type*) [CommRing R] [AddCommGroup V] [Module R V]:=AddMonoidAlgebra (E R V) (Exp C)
def prod (a b:A R C V):A R C V:=((⟨a⟩:Poly R C V)*(⟨b⟩:Poly R C V)).coeff
def parity:EndA R C V:=Finsupp.lsum R (fun m=>(Finsupp.lsingle m).comp parityE.toLinearMap)
lemma parity_read(m:Exp C)(e:E R V):parity (Finsupp.single m e)=Finsupp.single m (parityE e):=by
  rw [parity,Finsupp.lsum_single];rfl
lemma prod_single(m n:Exp C)(e z:E R V):
    prod (Finsupp.single m e) (Finsupp.single n z)=Finsupp.single (m+n) (e*z):=
  congrArg AddMonoidAlgebra.coeff (AddMonoidAlgebra.single_mul_single m n e z)
lemma prod_add_left(a b z:A R C V):prod (a+b) z=prod a z+prod b z:=
  congrArg AddMonoidAlgebra.coeff (add_mul (⟨a⟩:Poly R C V) ⟨b⟩ ⟨z⟩)
lemma prod_add_right(a b z:A R C V):prod a (b+z)=prod a b+prod a z:=
  congrArg AddMonoidAlgebra.coeff (mul_add (⟨a⟩:Poly R C V) ⟨b⟩ ⟨z⟩)
lemma prod_zero_left(a:A R C V):prod 0 a=0:=congrArg AddMonoidAlgebra.coeff (zero_mul (⟨a⟩:Poly R C V))
lemma prod_zero_right(a:A R C V):prod a 0=0:=congrArg AddMonoidAlgebra.coeff (mul_zero (⟨a⟩:Poly R C V))
lemma prod_smul_left(r:R)(a b:A R C V):prod (r • a) b=r • prod a b:=
  congrArg AddMonoidAlgebra.coeff (smul_mul_assoc r (⟨a⟩:Poly R C V) (⟨b⟩:Poly R C V))
lemma prod_smul_right(r:R)(a b:A R C V):prod a (r • b)=r • prod a b:=
  congrArg AddMonoidAlgebra.coeff (mul_smul_comm r (⟨a⟩:Poly R C V) (⟨b⟩:Poly R C V))

lemma drop_add_left(c:C)(m n:Exp C)(h:0<m c):drop c (m+n)=drop c m+n:=by
  ext j
  simp only [drop,Finsupp.tsub_apply,Finsupp.add_apply]
  by_cases hj:j=c
  · subst j;simp;omega
  · simp [Finsupp.single_eq_of_ne hj]
lemma drop_add_right(c:C)(m n:Exp C)(h:0<n c):drop c (m+n)=m+drop c n:=by
  rw [add_comm m n,drop_add_left c n m h,add_comm]

lemma P_prod_single (q:Module.Dual R V) (m n:Exp C) (e z:E R V):
    P q (prod (Finsupp.single m e) (Finsupp.single n z))=
      prod (P q (Finsupp.single m e)) (Finsupp.single n z)+
      prod (parity (Finsupp.single m e)) (P q (Finsupp.single n z)):=by
  rw [prod_single,P_read,P_read,parity_read,P_read,prod_single,prod_single,K_mul,Finsupp.single_add]
lemma F_prod_single (f:C→V) (c:C) (m n:Exp C) (e z:E R V):
    F f c (prod (Finsupp.single m e) (Finsupp.single n z))=
      prod (F f c (Finsupp.single m e)) (Finsupp.single n z)+
      prod (parity (Finsupp.single m e)) (F f c (Finsupp.single n z)):=by
  rw [prod_single,F_read,F_read,F_read,parity_read,prod_smul_left,prod_smul_right,prod_single,prod_single,
    Finsupp.add_apply,Nat.cast_add,add_smul,←W_mul_left,←W_mul_right]
  congr 1
  · by_cases hm:0<m c
    · rw [drop_add_left c m n hm]
    · have h:m c=0:=by omega
      rw [h,Nat.cast_zero,zero_smul,zero_smul]
  · by_cases hn:0<n c
    · rw [drop_add_right c m n hn]
    · have h:n c=0:=by omega
      rw [h,Nat.cast_zero,zero_smul,zero_smul]

lemma sum_prod_left (s:Finset C) (g:C→A R C V) (a:A R C V):
    prod (∑c∈s,g c) a=∑c∈s,prod (g c) a:=by
  induction s using Finset.induction_on with
  | empty=>simp [prod_zero_left]
  | insert c s h IH=>rw [sum_insert h,sum_insert h,prod_add_left,IH]
lemma sum_prod_right (s:Finset C) (a:A R C V) (g:C→A R C V):
    prod a (∑c∈s,g c)=∑c∈s,prod a (g c):=by
  induction s using Finset.induction_on with
  | empty=>simp [prod_zero_right]
  | insert c s h IH=>rw [sum_insert h,sum_insert h,prod_add_right,IH]

theorem Q_prod_single (q:Module.Dual R V) (f:C→V) (m n:Exp C) (e z:E R V):
    Q q f (prod (Finsupp.single m e) (Finsupp.single n z))=
      prod (Q q f (Finsupp.single m e)) (Finsupp.single n z)+
      prod (parity (Finsupp.single m e)) (Q q f (Finsupp.single n z)):=by
  simp only [Q,LinearMap.add_apply,LinearMap.sum_apply,prod_add_left,prod_add_right,
    sum_prod_left,sum_prod_right,P_prod_single,F_prod_single,sum_add_distrib]
  abel

theorem signed_Leibniz (q:Module.Dual R V) (f:C→V) (a b:A R C V):
    Q q f (prod a b)=prod (Q q f a) b+prod (parity a) (Q q f b):=by
  induction a using Finsupp.induction_linear with
  | zero=>simp [prod_zero_left]
  | add a z ha hz=>simp only [prod_add_left,map_add,ha,hz];abel
  | single m e =>
    induction b using Finsupp.induction_linear with
    | zero=>simp [prod_zero_right]
    | add b z hb hz=>simp only [prod_add_right,map_add,hb,hz];abel
    | single n z=>exact Q_prod_single q f m n e z

#print axioms signed_Leibniz
end AdS5CFT4.SUSY.BMNGeneric
