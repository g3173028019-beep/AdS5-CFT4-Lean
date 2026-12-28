import AdS5CFT4.SUSY.HarmonicGramReindex
/-! Actual two-site bosonic derivatives and fermionic contractions
are carried to the existing finite-mode FullMixed operators by
the genuine algebraic Fock equivalence. Every relation is on
the full finite-support module, not only on free formal words. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MvPolynomial
open scoped Classical TensorProduct

lemma pair_basis_read (m:Bool×BI→₀ℕ) (s:Finset (Bool×Fin 4)):
    basis (m,s)=monomial m (1:ℂ)⊗ₜ[ℂ]exteriorBasis s := by unfold basis;simp

lemma occEq_apply (m:Bool×BI→₀ℕ) (q:FullMixed.Color 8 1):
    occEq m q=m (bIndex.symm q) :=rfl

lemma occEq_up (m:Bool×BI→₀ℕ) (q:Bool×BI):
    occEq (m+Finsupp.single q 1)=FullMixed.up (bIndex q) (occEq m) := by
  ext p
  by_cases H:p=bIndex q
  · subst p;simp [occEq_apply,FullMixed.up]
  · have E:bIndex.symm p≠q:=by intro J;apply H;simpa using congrArg bIndex J
    simp [occEq_apply,FullMixed.up,Finsupp.single_apply,H,Ne.symm H,E,Ne.symm E]

lemma occEq_dn (m:Bool×BI→₀ℕ) (q:Bool×BI):
    occEq (m-Finsupp.single q 1)=FullMixed.dn (bIndex q) (occEq m) := by
  ext p
  by_cases H:p=bIndex q
  · subst p;simp [occEq_apply,FullMixed.dn,Finsupp.tsub_apply]
  · have E:bIndex.symm p≠q:=by intro J;apply H;simpa using congrArg bIndex J
    simp [occEq_apply,FullMixed.dn,Finsupp.tsub_apply,Finsupp.single_apply,H,Ne.symm H,E,Ne.symm E]

theorem pair_BC_read (s:Bool) (i:BI) :
    pairEq.toLinearMap.comp (BC s i)=(FullMixed.BC (bIndex (s,i))).comp pairEq.toLinearMap := by
  apply basis.ext
  rintro ⟨m,e⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,pair_basis_read,BC_tmul]
  rw [X,monomial_mul_monomial,one_mul,add_comm (Finsupp.single (s,i) 1),pairEq_on_monomial,
    pairEq_on_monomial,FullMixed.BC_single,occEq_up]

theorem pair_BA_read (s:Bool) (i:BI) :
    pairEq.toLinearMap.comp (BA s i)=(FullMixed.BA (bIndex (s,i))).comp pairEq.toLinearMap := by
  apply basis.ext
  rintro ⟨m,e⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,pair_basis_read,BA_tmul,pderiv_monomial,one_mul]
  have E:monomial (m-Finsupp.single (s,i) 1) (m (s,i):ℂ)=
      (m (s,i):ℂ) • monomial (m-Finsupp.single (s,i) 1) 1:=by simp [smul_monomial]
  rw [E,←TensorProduct.smul_tmul',map_smul,pairEq_on_monomial,pairEq_on_monomial,
    FullMixed.BA_single,occEq_dn,occEq_apply,bIndex.symm_apply_apply]

lemma fEq_contract (q:Bool×Fin 4) (v:F (Fin 4)):
    fEq (CliffordAlgebra.contractLeft (cov q.1 q.2) v)=
      (fs (fIndex q))⁻¹ • DerivativeFermion.A (fIndex q) (fEq v) := by
  have E:(LinearMap.proj (R:=ℂ) (φ:=fun _ :FullMixed.Odd 8 1=>ℂ) (fIndex q)).comp vEq.toLinearMap=
      fs (fIndex q) • cov q.1 q.2 := by
    apply LinearMap.ext
    intro u
    simp [cov,vEq_apply]
  have H:=actual_contract_natural vEq.toLinearMap
      (LinearMap.proj (R:=ℂ) (φ:=fun _ :FullMixed.Odd 8 1=>ℂ) (fIndex q)) v
  rw [E,map_smul,LinearMap.smul_apply,map_smul] at H
  change DerivativeFermion.A (fIndex q) (fEq v)=
    fs (fIndex q) • fEq (CliffordAlgebra.contractLeft (cov q.1 q.2) v) at H
  rw [H,smul_smul,inv_mul_cancel₀ (fs_nonzero _),one_smul]

theorem pair_FC_read (s:Bool) (i:Fin 4) :
    pairEq.toLinearMap.comp (FC s i)=(fs (fIndex (s,i)) • FullMixed.FCraw (fIndex (s,i))).comp pairEq.toLinearMap := by
  apply basis.ext
  rintro ⟨m,e⟩
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearEquiv.coe_coe,pair_basis_read,FC_tmul,pairEq_on_monomial,
    fEq_mul,fEq_letter,smul_mul_assoc,FullMixed.FCraw_single]
  rw [fEq_letter (s,i),smul_mul_assoc,Finsupp.smul_single]
  rfl

theorem pair_FA_read (s:Bool) (i:Fin 4) :
    pairEq.toLinearMap.comp (FA s i)=((fs (fIndex (s,i)))⁻¹ • FullMixed.FAraw (fIndex (s,i))).comp pairEq.toLinearMap := by
  apply basis.ext
  rintro ⟨m,e⟩
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearEquiv.coe_coe,pair_basis_read,FA_tmul,pairEq_on_monomial,
    fEq_contract,FullMixed.FAraw_single]
  rw [fEq_contract (s,i),Finsupp.smul_single]

#print axioms pair_BC_read
#print axioms pair_BA_read
#print axioms pair_FC_read
#print axioms pair_FA_read
end AdS5CFT4.SUSY.HarmonicPair
