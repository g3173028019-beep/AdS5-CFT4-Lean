import AdS5CFT4.SUSY.DerivativeFermionGaugeCommute
/-! Independent decoupling of every finite derivative-level
central fermion. The SU(N) trace constraint is the common
kernel of actual central contractions, not just a label. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DerivativeFermion
def Z {K N:ℕ}(r:Fin K):Op K N:=∑i:Fin N,A (r,i,i)
def T {K N:ℕ}(r:Fin K):Fock K N:=∑i:Fin N,χ (r,i,i)
lemma Z_vac {K N:ℕ}(r:Fin K):Z (N:=N) r (1:Fock K N)=0:=by
 simp [Z,LinearMap.sum_apply,A_vac]
lemma Z_left{K N:ℕ}(r:Fin K)(p:Mode K N)(w:Fock K N):
 Z r (χ p*w)=(if p.1=r∧p.2.1=p.2.2 then w else 0)-χ p*Z r w:=by
 rcases p with ⟨m,i,j⟩
 unfold Z
 simp only [LinearMap.sum_apply,car_mul,Finset.sum_sub_distrib,Finset.mul_sum]
 congr 1
 by_cases E:m=r <;>by_cases F:i=j
 · subst m;subst j
   simp [δ,Prod.mk.injEq,ite_smul,Finset.sum_ite_eq']
 · have H(k:Fin N):¬(k=i∧k=j):=by intro ⟨a,b⟩;exact F (a.symm.trans b)
   simp [δ,Prod.mk.injEq,E,F,H]
 · simp [δ,Prod.mk.injEq,E,Ne.symm E]
 · simp [δ,Prod.mk.injEq,E,Ne.symm E]
lemma Z_Φ_left{K N:ℕ}(r:Fin K)(m:ℕ)(i j:Fin N)(w:Fock K N):
 Z r (Φ K N m i j*w)=(if m=r.val+1∧i=j then w else 0)-Φ K N m i j*Z r w:=by
 cases m with
 | zero=>simp [Φ]
 | succ m=>
   by_cases h:m<K
   · rw [show Φ K N (m+1)=ψ K N m from rfl,ψ_read h,Z_left]
     simp [Fin.ext_iff]
   · have E:m≠r.val:=by intro H;subst m;exact h r.isLt
     simp [Φ,ψ,h,E]
lemma Z_pair_left{K N:ℕ}(r:Fin K)(m n:ℕ)(i j:Fin N)(w:Fock K N):
 Z r ((Φ K N m*Φ K N n) i j*w)=
  (if m=r.val+1 then Φ K N n i j*w else 0)-
  (if n=r.val+1 then Φ K N m i j*w else 0)+(Φ K N m*Φ K N n) i j*Z r w:=by
 simp only [Matrix.mul_apply,Finset.sum_mul,map_sum,mul_assoc,Z_Φ_left,mul_sub,sub_sub,sub_mul,
  Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
  Finset.mem_univ,if_true]
 by_cases E:m=r.val+1 <;>by_cases F:n=r.val+1 <;>
  simp [E,F,mul_assoc,Finset.sum_ite_eq,Finset.sum_ite_eq'] <;>abel
theorem Z_dgen_left{K N:ℕ}(r:Fin K)(p:Mode K N)(w:Fock K N):
 Z r (dgen p*w)=dgen p*Z r w:=by
 unfold dgen dΦ conv
 simp only [Matrix.smul_apply,Matrix.sum_apply,smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,
  Z_pair_left,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 have E:=Finset.Nat.sum_antidiagonal_swap (n:=p.1.val+1) (f:=fun x=>
   if x.2=r.val+1 then Φ K N x.1 p.2.1 p.2.2*w else 0)
 change (∑x∈Finset.antidiagonal (p.1.val+1),if x.1=r.val+1 then Φ K N x.2 p.2.1 p.2.2*w else 0)=
    (∑x∈Finset.antidiagonal (p.1.val+1),if x.2=r.val+1 then Φ K N x.1 p.2.1 p.2.2*w else 0) at E
 rw [E,sub_self,zero_add]
lemma ZQ_letter{K N:ℕ}(r:Fin K)(p:Mode K N)(w:Fock K N):
 Z r (Q K N (χ p*w))+Q K N (Z r (χ p*w))=
 χ p*(Z r (Q K N w)+Q K N (Z r w)):=by
 rw [actual_Q_left,map_sub,Z_dgen_left,Z_left,Z_left,map_sub,actual_Q_left]
 by_cases E:p.1=r∧p.2.1=p.2.2 <;>simp [E,mul_add] <;>abel
lemma ZQ_iota{K N:ℕ}(r:Fin K)(v:Vec K N)(w:Fock K N):
 Z r (Q K N (ExteriorAlgebra.ι ℂ v*w))+Q K N (Z r (ExteriorAlgebra.ι ℂ v*w))=
 ExteriorAlgebra.ι ℂ v*(Z r (Q K N w)+Q K N (Z r w)):=by
 conv_lhs=>rw [basis_span v]
 conv_rhs=>rw [basis_span v]
 have E(p:Mode K N):ExteriorAlgebra.ι ℂ (basis p)=χ p:=rfl
 simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,E,←Finset.sum_add_distrib,←smul_add,ZQ_letter]
theorem ZQ_all{K N:ℕ}(r:Fin K)(w:Fock K N):Z r (Q K N w)+Q K N (Z r w)=0:=by
 induction w using CliffordAlgebra.left_induction with
 | algebraMap c=>simp [Algebra.algebraMap_eq_smul_one,Z_vac,Q_vac]
 | add u v hu hv=>
   simp only [map_add]
   calc _=(Z r (Q K N u)+Q K N (Z r u))+(Z r (Q K N v)+Q K N (Z r v)):=by abel
        _=0:=by rw [hu,hv,add_zero]
 | ι_mul w v hw=>
   change Z r (Q K N (ExteriorAlgebra.ι ℂ v*w))+Q K N (Z r (ExteriorAlgebra.ι ℂ v*w))=0
   rw [ZQ_iota,hw,mul_zero]
theorem ZQ_anticomm{K N:ℕ}(r:Fin K):Z (N:=N) r*Q K N+Q K N*Z r=0:=by
 apply LinearMap.ext;intro w
 exact ZQ_all r w
#print axioms Z_dgen_left
#print axioms ZQ_anticomm
end AdS5CFT4.SUSY.DerivativeFermion
