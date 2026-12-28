import AdS5CFT4.SUSY.FullMixedAdjoint
/-! A common normalized letter basis for an arbitrary finite collection
of physical even/odd singleton modes, with exact positive Gram. The raw
fermion exterior basis includes divided-jet weights; the normalization
is a positive diagonal change of actual basis, preserving CAR. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
set_option backward.isDefEq.respectTransparency false
lemma Adj_smul{K L N:ℕ}{A B:Op K L N}(h:Adj A B)(c:ℂ):
 Adj (c • A) (star c • B):=by
 intro u v
 simp only [LinearMap.smul_apply,gram_smul_left,gram_smul_right,h u v]
def fscale{L N:ℕ}(p:Odd L N):ℂ:=(Real.sqrt (DerivativeFermion.mjWeight p):ℂ)
lemma fscale_pos{L N:ℕ}(p:Odd L N):0<Real.sqrt (DerivativeFermion.mjWeight p):=
 Real.sqrt_pos.2 (DerivativeFermion.radialWeight_pos _)
lemma fscale_ne{L N:ℕ}(p:Odd L N):fscale p≠0:=by
 unfold fscale
 exact_mod_cast (fscale_pos p).ne'
lemma fscale_real{L N:ℕ}(p:Odd L N):star (fscale p)=fscale p:=Complex.conj_ofReal _
lemma fscale_sq{L N:ℕ}(p:Odd L N):fscale p*fscale p=(DerivativeFermion.mjWeight p:ℂ):=by
 unfold fscale
 exact_mod_cast (Real.mul_self_sqrt (DerivativeFermion.radialWeight_pos p.1.val).le)
def FC{K L N:ℕ}(p:Odd L N):Op K L N:=(fscale p)⁻¹ • FCraw p
def FA{K L N:ℕ}(p:Odd L N):Op K L N:=fscale p • FAraw p
theorem FC_adjoint{K L N:ℕ}(p:Odd L N):Adj (FC (K:=K) p) (FA p):=by
 have E:=Adj_smul (FCraw_adjoint (K:=K) p) ((fscale p)⁻¹)
 change Adj (FC p) (star ((fscale p)⁻¹) • ((DerivativeFermion.mjWeight p:ℂ) • FAraw p)) at E
 have R:star ((fscale p)⁻¹)= (fscale p)⁻¹:=by
  change (starRingEnd ℂ) ((fscale p)⁻¹)=_
  rw [map_inv₀,starRingEnd_apply,fscale_real]
 rw [R,smul_smul,←fscale_sq,←mul_assoc ((fscale p)⁻¹),inv_mul_cancel₀ (fscale_ne p),one_mul] at E
 exact E
theorem normalizedCAR{K L N:ℕ}(p q:Odd L N):
 FA (K:=K) p*FC q+FC q*FA p=DerivativeFermion.δ p q • (1:Op K L N):=by
 unfold FA FC
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [mul_comm ((fscale q)⁻¹) (fscale p),←smul_add,actual_CAR]
 by_cases E:p=q
 · subst q;rw [mul_inv_cancel₀ (fscale_ne p),one_smul]
 · simp [DerivativeFermion.δ,E]
theorem normalized_odd_swap{K L N:ℕ}(p q:Odd L N):
 FC (K:=K) p*FC q= -(FC q*FC p):=by
 unfold FC
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [odd_creation_swap p q]
 module
abbrev Label(K L:ℕ):=Sum (Fin K) (Fin L)
abbrev MMode(K L N:ℕ):=Label K L×Fin N×Fin N
def create{K L N:ℕ}:MMode K L N→Op K L N
 | (.inl a,i,j)=>BC (a,i,j)
 | (.inr a,i,j)=>FC (a,i,j)
def remove{K L N:ℕ}:MMode K L N→Op K L N
 | (.inl a,i,j)=>BA (a,i,j)
 | (.inr a,i,j)=>FA (a,i,j)
theorem mode_adjoint{K L N:ℕ}(p:MMode K L N):Adj (create p) (remove p):=by
 rcases p with ⟨a,i,j⟩;cases a with
 | inl b=>exact BC_adjoint (b,i,j)
 | inr b=>exact FC_adjoint (b,i,j)
def odd{K L:ℕ}:Label K L→Bool
 | .inl _=>false
 | .inr _=>true
def koszul{K L:ℕ}(a b:Label K L):ℂ:=if odd a && odd b then -1 else 1
theorem creation_exchange{K L N:ℕ}(p q:MMode K L N):
 create p*create q=koszul p.1 q.1 • (create q*create p):=by
 rcases p with ⟨a,i,j⟩;rcases q with ⟨b,k,h⟩
 cases a <;>cases b
 · simp only [create,koszul,odd,Bool.false_and,Bool.false_eq_true,ite_false,one_smul]
   exact BC_commute _ _
 · simp only [create,koszul,odd,Bool.false_and,Bool.false_eq_true,ite_false,one_smul,FC,mul_smul_comm,smul_mul_assoc,cross_BCFC]
 · simp only [create,koszul,odd,Bool.true_and,Bool.false_eq_true,ite_false,one_smul,FC,mul_smul_comm,smul_mul_assoc,←cross_BCFC]
 · simp only [create,koszul,odd,Bool.true_and,ite_true,neg_one_smul]
   exact normalized_odd_swap _ _
#print axioms FC_adjoint
#print axioms normalizedCAR
#print axioms creation_exchange
end AdS5CFT4.SUSY.FullMixed
