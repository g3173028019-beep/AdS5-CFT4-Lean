import AdS5CFT4.SUSY.SingletonGramAdjoint

/-! Actual creation and annihilation are adjoint on the entire
algebraic Bargmann Fock, with the precise factorial weighting.
The proof checks the genuine polynomial monomial action
and extends from its genuine basis by sesquilinearity. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open MvPolynomial Finset
open scoped TensorProduct

theorem create_basis(i:BI)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 bCreate i (basis (m,s))=basis (m+Finsupp.single i 1,s):=by
 rw [basis_read,bCreate_tmul,basis_read,X,monomial_mul_monomial,one_mul,
  add_comm (Finsupp.single i 1) m]

theorem annih_basis(i:BI)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 bAnnih i (basis (m,s))=(m i:ℂ) • basis (m-Finsupp.single i 1,s):=by
 rw [basis_read,bAnnih_tmul,basis_read,pderiv_monomial,one_mul]
 rw [TensorProduct.smul_tmul']
 congr 1
 simp [smul_monomial]

theorem gram_weight_shift(i:BI)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 gramWeight (m+Finsupp.single i 1,s)=((m i:ℝ)+1)*gramWeight (m,s):=by
 unfold gramWeight
 have H(j:BI):(((m+Finsupp.single i 1:BI→₀ℕ) j).factorial:ℝ)=
  (if j=i then (m i:ℝ)+1 else 1)*((m j).factorial:ℝ):=by
  by_cases h:j=i
  · subst j;simp [Finsupp.add_apply,Nat.factorial_succ]
  · simp [Finsupp.add_apply,Finsupp.single_apply,h,Ne.symm h]
 simp_rw [H,prod_mul_distrib]
 simp

theorem boson_adjoint(i:BI):Adj (bCreate i) (bAnnih i):=by
 apply adjoint_extend
 rintro ⟨m,s⟩ ⟨n,t⟩
 rw [create_basis,annih_basis,gram_smul_right,gram_basis,gram_basis]
 by_cases H:(m+Finsupp.single i 1,s)=(n,t)
 · have hn:m+Finsupp.single i 1=n:=congrArg Prod.fst H
   have hs:s=t:=congrArg Prod.snd H
   subst n;subst t
   rw [if_pos rfl]
   have Z:m+Finsupp.single i 1-Finsupp.single i 1=m:=by
    ext j;simp [Finsupp.tsub_apply,Finsupp.add_apply]
   rw [Z,if_pos rfl,gram_weight_shift]
   push_cast
   simp [Finsupp.add_apply]
 · rw [if_neg H]
   by_cases h0:n i=0
   · simp [h0]
   · have H2:(m,s)≠(n-Finsupp.single i 1,t):=by
      intro h
      apply H
      have hm:m=n-Finsupp.single i 1:=congrArg Prod.fst h
      have hs:s=t:=congrArg Prod.snd h
      rw [hm,hs,Finsupp.sub_add_single_one_cancel h0]
     rw [if_neg H2,mul_zero]

#print axioms create_basis
#print axioms annih_basis
#print axioms gram_weight_shift
#print axioms boson_adjoint
end AdS5CFT4.SUSY.Singleton
