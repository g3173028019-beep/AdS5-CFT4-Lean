import AdS5CFT4.SUSY.HarmonicIntegratedBasisWord
import AdS5CFT4.SUSY.FullMixedAdjoint
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Reuse the already measured unrestricted FullMixed radial
Gram on the actual two-singleton oscillator algebra, via
literal finite mode relabeling and positive normalization of
the weighted fermionic derivative coordinates. No Gram theorem
or exterior signs are independently re-enumerated. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MvPolynomial
open scoped Classical TensorProduct

abbrev MF := FullMixed.Mix 8 8 1
abbrev MO := FullMixed.Occ 8 1
abbrev EF := FullMixed.F 8 1
abbrev EV := DerivativeFermion.Vec 8 1

def bIndex : (Bool×BI) ≃ FullMixed.Color 8 1 :=
  Fintype.equivOfCardEq (by simp [BI,Singleton.Canonical.BI,FullMixed.Color])
def fIndex : (Bool×Fin 4) ≃ FullMixed.Odd 8 1 :=
  Fintype.equivOfCardEq (by simp [FullMixed.Odd,DerivativeFermion.Mode])

def occEq : (Bool×BI→₀ℕ) ≃ MO := (Finsupp.domCongr bIndex).toEquiv

def bEq : B BI ≃ₗ[ℂ] (MO→₀ℂ) :=
  (MvPolynomial.basisMonomials (Bool×BI) ℂ).repr.trans (Finsupp.domLCongr occEq)

lemma bEq_monomial (m:Bool×BI→₀ℕ) :
    bEq (monomial m 1)=Finsupp.single (occEq m) 1 := by
  have H:(MvPolynomial.basisMonomials (Bool×BI) ℂ).repr (monomial m 1)=Finsupp.single m 1 :=
    (MvPolynomial.basisMonomials (Bool×BI) ℂ).repr_self m
  rw [bEq,LinearEquiv.trans_apply,H,Finsupp.domLCongr_single]

def fs (p:FullMixed.Odd 8 1):ℂ := ((Real.sqrt (DerivativeFermion.mjWeight p):ℝ):ℂ)⁻¹
lemma fs_nonzero (p:FullMixed.Odd 8 1):fs p≠0:=by
  unfold fs DerivativeFermion.mjWeight
  exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (DerivativeFermion.radialWeight_pos _)).ne')

def vEq : FV (Fin 4) ≃ₗ[ℂ] EV where
  toFun v p:=fs p*v (fIndex.symm p)
  invFun v q:=(fs (fIndex q))⁻¹*v (fIndex q)
  left_inv v:=by ext q;simp [←mul_assoc,inv_mul_cancel₀ (fs_nonzero _)]
  right_inv v:=by ext p;simp [←mul_assoc,mul_inv_cancel₀ (fs_nonzero _)]
  map_add' u v:=by ext p;simp;ring
  map_smul' z u:=by ext p;simp;ring

@[simp] lemma vEq_apply (v:FV (Fin 4)) (p:FullMixed.Odd 8 1):vEq v p=fs p*v (fIndex.symm p):=rfl

lemma vEq_basis (q:Bool×Fin 4):
    vEq (basisV q.1 q.2)=fs (fIndex q) • DerivativeFermion.basis (fIndex q) := by
  ext p
  simp only [vEq_apply,basisV,DerivativeFermion.basis,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  by_cases H:p=fIndex q
  · subst p;simp
  · have E:fIndex.symm p≠q:=by intro J;apply H;simpa using congrArg fIndex J
    simp [E,H]

def fEq : F (Fin 4) ≃ₗ[ℂ] EF where
  toFun:=ExteriorAlgebra.map vEq.toLinearMap
  invFun:=ExteriorAlgebra.map vEq.symm.toLinearMap
  left_inv x:=by
    change ((ExteriorAlgebra.map vEq.symm.toLinearMap).comp (ExteriorAlgebra.map vEq.toLinearMap)) x=x
    rw [ExteriorAlgebra.map_comp_map]
    have E:vEq.symm.toLinearMap.comp vEq.toLinearMap=LinearMap.id:=by apply LinearMap.ext;intro v;exact vEq.symm_apply_apply v
    rw [E,ExteriorAlgebra.map_id];rfl
  right_inv x:=by
    change ((ExteriorAlgebra.map vEq.toLinearMap).comp (ExteriorAlgebra.map vEq.symm.toLinearMap)) x=x
    rw [ExteriorAlgebra.map_comp_map]
    have E:vEq.toLinearMap.comp vEq.symm.toLinearMap=LinearMap.id:=by apply LinearMap.ext;intro v;exact vEq.apply_symm_apply v
    rw [E,ExteriorAlgebra.map_id];rfl
  map_add':=map_add _
  map_smul':=map_smul _

lemma fEq_mul (u v:F (Fin 4)):fEq (u*v)=fEq u*fEq v:=map_mul (ExteriorAlgebra.map vEq.toLinearMap) _ _
lemma fEq_one:fEq (1:F (Fin 4))=1:=map_one (ExteriorAlgebra.map vEq.toLinearMap)
lemma fEq_letter (q:Bool×Fin 4):
    fEq (ExteriorAlgebra.ι ℂ (basisV q.1 q.2))=fs (fIndex q) • DerivativeFermion.χ (fIndex q) := by
  change ExteriorAlgebra.map vEq.toLinearMap (ExteriorAlgebra.ι ℂ _)=_
  rw [ExteriorAlgebra.map_apply_ι]
  change ExteriorAlgebra.ι ℂ (vEq (basisV q.1 q.2))=_
  rw [vEq_basis,map_smul,DerivativeFermion.χ]

def pairEq : PairFock ≃ₗ[ℂ] MF :=
  (TensorProduct.congr bEq fEq).trans (TensorProduct.finsuppScalarLeft ℂ EF MO)

lemma pairEq_on_monomial (m:Bool×BI→₀ℕ) (v:F (Fin 4)):
    pairEq (monomial m 1⊗ₜ[ℂ]v)=Finsupp.single (occEq m) (fEq v) := by
  unfold pairEq
  rw [LinearEquiv.trans_apply,TensorProduct.congr_tmul,bEq_monomial]
  ext t
  rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
  by_cases H:t=occEq m <;> simp [H]

#print axioms pairEq_on_monomial
#print axioms fEq_letter
end AdS5CFT4.SUSY.HarmonicPair
