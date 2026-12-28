import AdS5CFT4.SUSY.CompactMixedHamiltonian
import AdS5CFT4.SUSY.DerivativeFermionGauge
/-! Actual infinitesimal finite-color gauge generators on the
full mixed super-Bargmann Fock, including both oscillator
species. The true mixed H gauge invariance follows from these
measured creation transformations, not a postulated singlet
decomposition. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def δ{N:ℕ}(p q:Color N):ℂ:=if p=q then 1 else 0
def comm{N:ℕ}(A B:Op N):Op N:=A*B-B*A
lemma comm_addL{N:ℕ}(A B C:Op N):comm (A+B) C=comm A C+comm B C:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add]
 abel
lemma comm_subL{N:ℕ}(A B C:Op N):comm (A-B) C=comm A C-comm B C:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sub_apply,Module.End.mul_apply,map_sub]
 abel
lemma comm_sumL{N:ℕ}{ι:Type*}(s:Finset ι)(f:ι→Op N)(A:Op N):
 comm (∑i∈s,f i) A=∑i∈s,comm (f i) A:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.sum_apply,map_sum]
 rw [Finset.sum_sub_distrib]
lemma comm_mulR{N:ℕ}(A B C:Op N):comm A (B*C)=comm A B*C+B*comm A C:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_sub]
 abel
lemma comm_subR{N:ℕ}(A B C:Op N):comm A (B-C)=comm A B-comm A C:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sub_apply,Module.End.mul_apply,map_sub]
 abel
lemma comm_addR{N:ℕ}(A B C:Op N):comm A (B+C)=comm A B+comm A C:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_add]
 abel
lemma comm_zero{N:ℕ}{A B:Op N}:comm A B=0↔A*B=B*A:=by
 constructor
 · intro h
   apply LinearMap.ext;intro v
   have E:=LinearMap.congr_fun h v
   change A (B v)-B (A v)=0 at E
   exact sub_eq_zero.mp E
 · intro h
   apply LinearMap.ext;intro v
   have E:=LinearMap.congr_fun h v
   change A (B v)=B (A v) at E
   change A (B v)-B (A v)=0
   rw [E,sub_self]
lemma BC_commute{N:ℕ}(p q:Color N):BC p*BC q=BC q*BC p:=by
 apply Finsupp.lhom_ext;intro t u
 simp only [Module.End.mul_apply,BC_single,up]
 rw [add_right_comm]
lemma boson_color{N:ℕ}(p q r:Color N):
 comm (BC p*BA q) (BC r)=δ q r • BC p:=by
 unfold comm
 calc
  _=BC p*(BA q*BC r)-(BC r*BC p)*BA q:=by noncomm_ring
  _=BC p*(BA q*BC r-BC r*BA q):=by
    rw [BC_commute r p]
    apply LinearMap.ext;intro v
    simp only [LinearMap.sub_apply,Module.End.mul_apply,map_sub]
  _=_:=by rw [actual_CCR];by_cases E:q=r <;>simp [δ,E]
lemma fermion_color{N:ℕ}(p q r:Color N):
 comm (FC p*FA q) (FC r)=δ q r • FC p:=by
 apply Finsupp.lhom_ext
 intro t u
 simp only [comm,LinearMap.sub_apply,Module.End.mul_apply,FC_single,FA_single,LinearMap.smul_apply]
 have E:=DerivativeFermion.CA_left (mode p) (mode q) (mode r) u
 change DerivativeFermion.C (mode p) (DerivativeFermion.A (mode q) (DerivativeFermion.χ (mode r)*u))=
   DerivativeFermion.δ (mode q) (mode r) • (DerivativeFermion.χ (mode p)*u)+
     DerivativeFermion.χ (mode r)*DerivativeFermion.C (mode p) (DerivativeFermion.A (mode q) u) at E
 have D:DerivativeFermion.δ (mode q) (mode r)=δ q r:=by
  rcases q with ⟨a,b⟩;rcases r with ⟨i,j⟩
  simp [DerivativeFermion.δ,δ,mode,Prod.mk.injEq]
 rw [show DerivativeFermion.C (mode r) u=DerivativeFermion.χ (mode r)*u from rfl,E,D]
 rw [show DerivativeFermion.C (mode r) (DerivativeFermion.C (mode p) (DerivativeFermion.A (mode q) u))=
   DerivativeFermion.χ (mode r)*DerivativeFermion.C (mode p) (DerivativeFermion.A (mode q) u) from rfl]
 have J(z:ℂ)(w:F N):Finsupp.single t (z • w)=z • (Finsupp.single t w:Mix N):=
   map_smul (Finsupp.lsingle t) z w
 rw [Finsupp.single_add,J,add_sub_cancel_right]
 rfl
lemma boson_fermion_color{N:ℕ}(p q r:Color N):comm (BC p*BA q) (FC r)=0:=by
 unfold comm
 calc
  _=BC p*(BA q*FC r)-(FC r*BC p)*BA q:=by noncomm_ring
  _=0:=by rw [cross_BAFC,←cross_BCFC p r,mul_assoc];abel
lemma fermion_boson_color{N:ℕ}(p q r:Color N):comm (FC p*FA q) (BC r)=0:=by
 unfold comm
 calc
  _=FC p*(FA q*BC r)-(BC r*FC p)*FA q:=by noncomm_ring
  _=0:=by rw [←cross_CA r q,cross_BCFC r p,mul_assoc];abel
def GB{N:ℕ}(a b:Fin N):Op N:=∑k:Fin N,(BC (a,k)*BA (b,k)-BC (k,b)*BA (k,a))
def GF{N:ℕ}(a b:Fin N):Op N:=∑k:Fin N,(FC (a,k)*FA (b,k)-FC (k,b)*FA (k,a))
def G{N:ℕ}(a b:Fin N):Op N:=GB a b+GF a b
theorem actual_G_BC{N:ℕ}(a b i j:Fin N):
 comm (G a b) (BC (i,j))=(if b=i then BC (a,j) else 0)-(if a=j then BC (i,b) else 0):=by
 apply LinearMap.ext;intro v
 unfold G GB GF
 simp only [comm_addL,comm_sumL,comm_subL,boson_color,fermion_boson_color,sub_zero,Finset.sum_const_zero,add_zero,
  Finset.sum_sub_distrib,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,Finset.sum_const_zero,sub_self,zero_add,add_zero]
 by_cases E:b=i <;>by_cases H:a=j <;>
   simp [δ,Prod.mk.injEq,E,H,ite_smul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',apply_ite]
theorem actual_G_FC{N:ℕ}(a b i j:Fin N):
 comm (G a b) (FC (i,j))=(if b=i then FC (a,j) else 0)-(if a=j then FC (i,b) else 0):=by
 apply LinearMap.ext;intro v
 unfold G GB GF
 simp only [comm_addL,comm_sumL,comm_subL,fermion_color,boson_fermion_color,sub_zero,Finset.sum_const_zero,zero_add,
  Finset.sum_sub_distrib,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,Finset.sum_const_zero,sub_self,zero_add,add_zero]
 by_cases E:b=i <;>by_cases H:a=j <;>
   simp [δ,Prod.mk.injEq,E,H,ite_smul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',apply_ite]
lemma Adj_add{N:ℕ}{A B C D:Op N}(h:Adj A B)(k:Adj C D):Adj (A+C) (B+D):=by
 intro u v;simp only [LinearMap.add_apply,gram_add_left,gram_add_right,h u v,k u v]
theorem G_adjoint{N:ℕ}(a b:Fin N):Adj (G a b) (G b a):=by
 apply Adj_add
 · unfold GB
   apply Adj_sum;intro k _
   exact Adj_sub (Adj_mul (BC_adjoint (a,k)) (Adj_symm (BC_adjoint (b,k))))
    (Adj_mul (BC_adjoint (k,b)) (Adj_symm (BC_adjoint (k,a))))
 · unfold GF
   apply Adj_sum;intro k _
   exact Adj_sub (Adj_mul (FC_adjoint (a,k)) (Adj_symm (FC_adjoint (b,k))))
    (Adj_mul (FC_adjoint (k,b)) (Adj_symm (FC_adjoint (k,a))))
#print axioms actual_G_BC
#print axioms actual_G_FC
#print axioms G_adjoint
end AdS5CFT4.SUSY.CompactMixed
