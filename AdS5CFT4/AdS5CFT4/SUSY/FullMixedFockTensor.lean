import AdS5CFT4.SUSY.FullMixedSUWordCut
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
/-! Identify the actual mixed finite-support Fock model with
the tensor product of the genuinely commuting boson polynomial
algebra and the original exterior algebra. Every normalized
creator is literal multiplication by its physical generator.
This provides algebraic substitution, not only permutation
of distinct modes, for stable finite-color trace markers. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped TensorProduct BigOperators
open MvPolynomial
abbrev EPoly (K N:ℕ):=MvPolynomial (Color K N) ℂ
abbrev TPoly (K L N:ℕ):=EPoly K N ⊗[ℂ] F L N
def fockTensor (K L N:ℕ):Mix K L N≃ₗ[ℂ]TPoly K L N:=
    (TensorProduct.equivFinsuppOfBasisLeft (N:=F L N) (MvPolynomial.basisMonomials (Color K N) ℂ)).symm

theorem tensor_single {K L N:ℕ}(t:Occ K N)(v:F L N):
    fockTensor K L N (Finsupp.single t v)=monomial t (1:ℂ) ⊗ₜ[ℂ] v :=by
  apply (fockTensor K L N).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = (TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials (Color K N) ℂ)) _
  change Finsupp.single t v=TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials (Color K N) ℂ)
    ((MvPolynomial.basisMonomials (Color K N) ℂ) t ⊗ₜ[ℂ] v)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
  have E:(MvPolynomial.basisMonomials (Color K N) ℂ).repr ((MvPolynomial.basisMonomials (Color K N) ℂ) t)=Finsupp.single t 1:=by
    exact (MvPolynomial.basisMonomials (Color K N) ℂ).repr_self t
  rw [E]
  ext i
  by_cases J:i=t
  · subst i;simp
  · simp [Finsupp.single_apply,J,Ne.symm J]

theorem tensor_vacuum (K L N:ℕ):fockTensor K L N (vacuum K L N)=1:=by
  rw [vacuum,tensor_single]
  simp [Algebra.TensorProduct.one_def]

def gen {K L N:ℕ}:MMode K L N→TPoly K L N
  | (.inl a,i,j)=>MvPolynomial.X (a,i,j) ⊗ₜ[ℂ] 1
  | (.inr a,i,j)=>1 ⊗ₜ[ℂ] ((fscale (a,i,j))⁻¹ • DerivativeFermion.χ (a,i,j))

theorem tensor_create {K L N:ℕ}(p:MMode K L N)(v:Mix K L N):
    fockTensor K L N (create p v)=gen p*fockTensor K L N v:=by
  have E: (fockTensor K L N).toLinearMap.comp (create p)=
        (LinearMap.mulLeft ℂ (gen p)).comp (fockTensor K L N).toLinearMap:=by
    apply Finsupp.lhom_ext
    intro t u
    change fockTensor K L N (create p (Finsupp.single t u))=gen p*fockTensor K L N (Finsupp.single t u)
    rcases p with ⟨a,i,j⟩
    cases a with
    | inl a=>
      rw [create,BC_single,tensor_single,tensor_single,gen,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
      congr 1
      rw [X,monomial_mul_monomial,one_mul,add_comm]
      rfl
    | inr a=>
      simp only [create,FC,LinearMap.smul_apply,FCraw_single,map_smul,tensor_single,gen,
        Algebra.TensorProduct.tmul_mul_tmul,one_mul,DerivativeFermion.C,LinearMap.mulLeft_apply,
        smul_mul_assoc,TensorProduct.tmul_smul]
  exact LinearMap.congr_fun E v

theorem tensor_word {K L N:ℕ}(w:Word K L N):
    fockTensor K L N (wordState w)=(w.map gen).prod:=by
  induction w with
  | nil=>simp [wordState,tensor_vacuum]
  | cons p w IH=>simp only [wordState,tensor_create,IH,List.map_cons,List.prod_cons]

#print axioms tensor_single
#print axioms tensor_create
#print axioms tensor_word
end AdS5CFT4.SUSY.FullMixed
