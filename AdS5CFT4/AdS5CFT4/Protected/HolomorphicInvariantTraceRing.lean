import AdS5CFT4.Protected.SingleParticleQuadraticGround
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The measured homogeneous literal trace sector is the ENTIRE
holomorphic polynomial ring invariant under genuine compact U(N)
conjugation in one complex adjoint, degree by degree. The proof
uses actual permutation conjugation for the diagonal restriction,
the exact symmetric diagonal image, then unitary diagonalization
of Hermitian matrices and the established polynomial separation.
It does not assume diagonalizability of an arbitrary complex
matrix or define the whole invariant ring to be a trace quotient. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Matrix MvPolynomial
open AdS5CFT4.Protected.TraceSplit (P)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix actual_operator_similarity actual_operator_homogeneous)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalOperator literalTrace)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (DiagPoly diagonalRestrict diagSlot diagMap symmetricLayer eval_diagonalRestrict)
open AdS4CFT3.M2ActualProtectedDiagonalSymmetricImage (actual_full_symmetric_diagonal_range)
open AdS4CFT3.M2ActualProtectedTraceHermitianRestriction (hermitian_polynomial_separates)
open scoped Classical ComplexConjugate
variable {N J:ℕ}

def invariantU(F:P N):Prop:=
 ∀ U:Mat N,U*Uᴴ=1→Uᴴ*U=1→∀ A:Mat N,
 eval (readMatrix (U*A*Uᴴ)) F=eval (readMatrix A) F

lemma perm_unitary(p:Equiv.Perm (Fin N)):
 (p.permMatrix ℂ)*(p.permMatrix ℂ)ᴴ=1∧(p.permMatrix ℂ)ᴴ*(p.permMatrix ℂ)=1:=by
 constructor
 · rw [conjTranspose_permMatrix,←permMatrix_mul,inv_mul_cancel,permMatrix_one]
 · rw [conjTranspose_permMatrix,←permMatrix_mul,mul_inv_cancel,permMatrix_one]
lemma perm_diagonal_slide(p:Equiv.Perm (Fin N))(v:Fin N→ℂ):
 p.permMatrix ℂ*diagonal v=diagonal (v∘p)*p.permMatrix ℂ:=by
 apply Matrix.ext;intro i j
 rw [mul_diagonal,diagonal_mul]
 have E:(p.permMatrix ℂ) i j=if p i=j then 1 else 0:=by
   simp [Equiv.Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply]
 rw [E]
 split_ifs with h
 · rw [←h];simp
 · simp
lemma perm_diagonal_conj(p:Equiv.Perm (Fin N))(v:Fin N→ℂ):
 p.permMatrix ℂ*diagonal v*(p.permMatrix ℂ)ᴴ=diagonal (v∘p):=by
 rw [perm_diagonal_slide,Matrix.mul_assoc,(perm_unitary p).1,mul_one]

lemma invariant_diag_sym(F:P N)(H:invariantU F):(diagonalRestrict F).IsSymmetric:=by
 intro p
 apply MvPolynomial.funext;intro v
 rw [eval_rename,eval_diagonalRestrict,eval_diagonalRestrict,←perm_diagonal_conj p v]
 exact H _ (perm_unitary p).1 (perm_unitary p).2 _

lemma diag_hom(F:P N)(h:F.IsHomogeneous J):(diagonalRestrict F).IsHomogeneous J:=by
 have E:=h.eval₂ C (diagSlot (N:=N)) (fun r=>isHomogeneous_C _ _) (n:=1) (fun e=>by
    unfold diagSlot
    split
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _)
 simpa [diagonalRestrict,aeval_def] using E

theorem invariant_in_gram(F:P N)(hd:F.IsHomogeneous J)(H:invariantU F):F∈GramHom N J:=by
 have L:diagonalRestrict F∈symmetricLayer N J:=⟨diag_hom F hd,invariant_diag_sym F H⟩
 rw [←actual_full_symmetric_diagonal_range N J] at L
 obtain ⟨a,ha⟩:=L
 change diagonalRestrict (literalOperator (N:=N) a)=diagonalRestrict F at ha
 have D:F-literalOperator (N:=N) a=0:=by
  apply hermitian_polynomial_separates
  intro A hA
  let U:=hA.eigenvectorUnitary
  let v:Fin N→ℂ:=Complex.ofReal ∘ hA.eigenvalues
  have hs:A=(U:Mat N)*diagonal v*star (U:Mat N):=by
    rw [hA.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
  have hU:(U:Mat N)*star (U:Mat N)=1:=Unitary.coe_mul_star_self U
  have hv:star (U:Mat N)*(U:Mat N)=1:=Unitary.coe_star_mul_self U
  have Hs:A=(U:Mat N)*diagonal v*(U:Mat N)ᴴ:=hs
  have S:eval (readMatrix ((U:Mat N)*diagonal v*(U:Mat N)ᴴ)) (literalOperator a)=eval (readMatrix (diagonal v)) (literalOperator a):=by
   change eval (readMatrix ((U:Mat N)*diagonal v*star (U:Mat N))) (literalOperator a)=_
   exact actual_operator_similarity a (diagonal v) (U:Mat N) (star (U:Mat N)) hv
  rw [map_sub,sub_eq_zero,Hs,H _ hU hv,S]
  rw [←eval_diagonalRestrict,←eval_diagonalRestrict,ha]
 have E:=sub_eq_zero.mp D
 rw [E]
 exact ⟨a,rfl⟩

theorem gram_is_invariant(F:P N)(h:F∈GramHom N J):F.IsHomogeneous J∧invariantU F:=by
 obtain ⟨a,rfl⟩:=h
 constructor
 · exact actual_operator_homogeneous (N:=N) a
 · intro U hU hv A
   exact actual_operator_similarity _ _ _ _ hv

theorem full_invariant_ring(F:P N):F∈wordSpan N J↔F.IsHomogeneous J∧invariantU F:=by
 constructor
 · intro H;exact gram_is_invariant F (wordSpan_le_hom N J H)
 · rintro ⟨hd,H⟩;exact hom_le_wordSpan N J (invariant_in_gram F hd H)

#print axioms invariant_in_gram
#print axioms full_invariant_ring
end AdS5CFT4.Protected.SingleParticle
