import AdS5CFT4.SUSY.CompactMixedGaugeDensity
/-! Two central oscillator constraints in the actual mixed
finite-color theory. Show the normal-ordered positive H commutes
with both singlet annihilators. Source center-free SU(N) is the
simultaneous Gauss and central kernel, not a U(N) trace shortcut. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def ZB(N:ℕ):Op N:=∑i:Fin N,BA (i,i)
def ZF(N:ℕ):Op N:=∑i:Fin N,FA (i,i)
def TB(N:ℕ):Op N:=∑i:Fin N,BC (i,i)
def TF(N:ℕ):Op N:=∑i:Fin N,FC (i,i)
lemma TB_adj(N:ℕ):Adj (TB N) (ZB N):=by
 unfold TB ZB;apply Adj_sum;intro i _;exact BC_adjoint (i,i)
lemma TF_adj(N:ℕ):Adj (TF N) (ZF N):=by
 unfold TF ZF;apply Adj_sum;intro i _;exact FC_adjoint (i,i)
lemma BCBA_comm{N:ℕ}(p q:Color N):comm (BA p) (BC q)=δ p q • 1:=by
 unfold comm δ;rw [actual_CCR];by_cases h:p=q <;>simp [h]
lemma FC_anti{N:ℕ}(p q:Color N):FC p*FC q+FC q*FC p=0:=by
 apply Finsupp.lhom_ext
 intro t u
 simp only [LinearMap.add_apply,Module.End.mul_apply,FC_single,LinearMap.zero_apply]
 rw [←Finsupp.single_add]
 change Finsupp.single t (DerivativeFermion.χ (mode p)*(DerivativeFermion.χ (mode q)*u)+
    DerivativeFermion.χ (mode q)*(DerivativeFermion.χ (mode p)*u))=0
 rw [←mul_assoc,DerivativeFermion.letter_swap (mode p) (mode q),neg_mul,mul_assoc,neg_add_cancel,Finsupp.single_zero]
lemma FAFC_anti{N:ℕ}(p q:Color N):FA p*FC q+FC q*FA p=δ p q • 1:=by
 apply Finsupp.lhom_ext
 intro t u
 simp only [LinearMap.add_apply,Module.End.mul_apply,FC_single,FA_single,LinearMap.smul_apply,Module.End.one_apply]
 change Finsupp.single t (DerivativeFermion.A (mode p) (DerivativeFermion.χ (mode q)*u))+
  Finsupp.single t (DerivativeFermion.χ (mode q)*DerivativeFermion.A (mode p) u)=_
 rw [←Finsupp.single_add,DerivativeFermion.car_mul,sub_add_cancel]
 have D:DerivativeFermion.δ (mode p) (mode q)=δ p q:=by
  rcases p with ⟨a,b⟩;rcases q with ⟨i,j⟩
  simp [DerivativeFermion.δ,δ,mode,Prod.mk.injEq]
 rw [D]
 exact map_smul (Finsupp.lsingle t) _ _
lemma ZB_BC{N:ℕ}(i j:Fin N):comm (ZB N) (BC (i,j))=if i=j then 1 else 0:=by
 unfold ZB
 simp only [comm_sumL,BCBA_comm]
 by_cases E:i=j
 · subst j;simp [δ,Prod.mk.injEq,ite_smul,Finset.sum_ite_eq']
 · have F(k:Fin N):¬(k=i∧k=j):=by intro ⟨a,b⟩;exact E (a.symm.trans b)
   simp [δ,Prod.mk.injEq,E,F]
lemma ZB_FC{N:ℕ}(p:Color N):comm (ZB N) (FC p)=0:=by
 unfold ZB
 rw [comm_sumL]
 apply LinearMap.ext;intro v
 simp only [comm,cross_BAFC,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,sub_self,Finset.sum_const_zero,LinearMap.zero_apply]
lemma ZF_BC{N:ℕ}(p:Color N):comm (ZF N) (BC p)=0:=by
 unfold ZF
 rw [comm_sumL]
 apply LinearMap.ext;intro v
 simp only [comm,←cross_CA,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,sub_self,Finset.sum_const_zero,LinearMap.zero_apply]
def anti{N:ℕ}(A B:Op N):Op N:=A*B+B*A
lemma anti_sumL{N:ℕ}{ι:Type*}(s:Finset ι)(f:ι→Op N)(A:Op N):
 anti (∑i∈s,f i) A=∑i∈s,anti (f i) A:=by
 apply LinearMap.ext;intro v
 simp only [anti,LinearMap.sum_apply,LinearMap.add_apply,Module.End.mul_apply,map_sum,Finset.sum_add_distrib]
lemma anti_sumR{N:ℕ}{ι:Type*}(s:Finset ι)(f:ι→Op N)(A:Op N):
 anti A (∑i∈s,f i)=∑i∈s,anti A (f i):=by
 apply LinearMap.ext;intro v
 simp only [anti,LinearMap.sum_apply,LinearMap.add_apply,Module.End.mul_apply,map_sum,Finset.sum_add_distrib]
lemma anti_subR{N:ℕ}(A B C:Op N):anti A (B-C)=anti A B-anti A C:=by
 apply LinearMap.ext;intro v
 simp only [anti,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_sub];abel
lemma anti_mul_first_even{N:ℕ}(A B C:Op N):
 anti A (B*C)=comm A B*C+B*anti A C:=by
 apply LinearMap.ext;intro v
 simp only [comm,anti,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_sub,map_add];abel
lemma anti_mul_first_odd{N:ℕ}(A B C:Op N):
 anti A (B*C)=anti A B*C-B*comm A C:=by
 apply LinearMap.ext;intro v
 simp only [comm,anti,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_sub,map_add];abel
lemma comm_mul_odd{N:ℕ}(A B C:Op N):
 comm A (B*C)=anti A B*C-B*anti A C:=by
 apply LinearMap.ext;intro v
 simp only [comm,anti,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_sub,map_add];abel
lemma ZF_FC{N:ℕ}(i j:Fin N):anti (ZF N) (FC (i,j))=if i=j then 1 else 0:=by
 unfold ZF anti
 rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
 simp only [FAFC_anti]
 by_cases E:i=j
 · subst j;simp [δ,Prod.mk.injEq,ite_smul,Finset.sum_ite_eq']
 · have F(k:Fin N):¬(k=i∧k=j):=by intro ⟨a,b⟩;exact E (a.symm.trans b)
   simp [δ,Prod.mk.injEq,E,F]
theorem ZB_Bplus{N:ℕ}(i j:Fin N):comm (ZB N) (Bplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Bplus,comm_sumR,comm_subR,comm_mulR,ZB_BC,ZB_FC,LinearMap.sum_apply,LinearMap.sub_apply,
  LinearMap.add_apply,Module.End.mul_apply,ite_op_read,map_ite_packet,Module.End.one_apply,
  LinearMap.zero_apply,map_zero,zero_add,add_zero,Finset.sum_sub_distrib]
 simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem ZB_Fplus{N:ℕ}(i j:Fin N):comm (ZB N) (Fplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Fplus,comm_sumR,comm_mulR,ZB_FC,LinearMap.sum_apply,LinearMap.add_apply,Module.End.mul_apply,
   LinearMap.zero_apply,map_zero,zero_add,Finset.sum_const_zero]
theorem ZF_Bplus{N:ℕ}(i j:Fin N):anti (ZF N) (Bplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Bplus,anti_sumR,anti_subR,anti_mul_first_even (ZF N) (BC _),anti_mul_first_odd (ZF N) (FC _),
  ZF_BC,ZF_FC,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,
  ite_op_read,map_ite_packet,Module.End.one_apply,LinearMap.zero_apply,map_zero,zero_add,sub_zero,
  Finset.sum_sub_distrib]
 simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem ZF_Fplus{N:ℕ}(i j:Fin N):comm (ZF N) (Fplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Fplus,comm_sumR,comm_mul_odd,ZF_FC,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,
  ite_op_read,map_ite_packet,Module.End.one_apply,LinearMap.zero_apply,map_zero,Finset.sum_sub_distrib]
 simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma TB_BC{N:ℕ}(p:Color N):comm (TB N) (BC p)=0:=by
 unfold TB;rw [comm_sumL];apply LinearMap.ext;intro v
 simp only [comm,BC_commute,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,sub_self,Finset.sum_const_zero,LinearMap.zero_apply]
lemma TB_FC{N:ℕ}(p:Color N):comm (TB N) (FC p)=0:=by
 unfold TB;rw [comm_sumL];apply LinearMap.ext;intro v
 simp only [comm,cross_BCFC,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,sub_self,Finset.sum_const_zero,LinearMap.zero_apply]
lemma TF_BC{N:ℕ}(p:Color N):comm (TF N) (BC p)=0:=by
 unfold TF;rw [comm_sumL];apply LinearMap.ext;intro v
 simp only [comm,←cross_BCFC,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,sub_self,Finset.sum_const_zero,LinearMap.zero_apply]
lemma TF_FC_anti{N:ℕ}(p:Color N):anti (TF N) (FC p)=0:=by
 unfold TF;rw [anti_sumL];simp only [anti,FC_anti,Finset.sum_const_zero]
lemma TB_Bplus{N:ℕ}(i j:Fin N):comm (TB N) (Bplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Bplus,comm_sumR,comm_subR,comm_mulR,TB_BC,TB_FC,LinearMap.sum_apply,LinearMap.sub_apply,
    LinearMap.add_apply,Module.End.mul_apply,LinearMap.zero_apply,map_zero,zero_add,sub_self,Finset.sum_const_zero]
lemma TB_Fplus{N:ℕ}(i j:Fin N):comm (TB N) (Fplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Fplus,comm_sumR,comm_mulR,TB_FC,LinearMap.sum_apply,LinearMap.add_apply,
    Module.End.mul_apply,LinearMap.zero_apply,map_zero,zero_add,Finset.sum_const_zero]
lemma TF_Bplus{N:ℕ}(i j:Fin N):anti (TF N) (Bplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Bplus,anti_sumR,anti_subR,anti_mul_first_even (TF N) (BC _),anti_mul_first_odd (TF N) (FC _),
  TF_BC,TF_FC_anti,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,
  LinearMap.zero_apply,map_zero,zero_add,sub_self,Finset.sum_const_zero]
lemma TF_Fplus{N:ℕ}(i j:Fin N):comm (TF N) (Fplus i j)=0:=by
 apply LinearMap.ext;intro v
 simp only [Fplus,comm_sumR,comm_mul_odd,TF_FC_anti,LinearMap.sum_apply,LinearMap.sub_apply,
  Module.End.mul_apply,LinearMap.zero_apply,map_zero,sub_self,Finset.sum_const_zero]
#print axioms ZB_Bplus
#print axioms ZF_Bplus
#print axioms ZF_Fplus
#print axioms TF_Bplus
end AdS5CFT4.SUSY.CompactMixed
