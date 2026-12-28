import AdS5CFT4.Moduli.CoulombRegulatedDiracSquare
/-! Actual leading chiral block of the literal Euclideanized Dirac
square, giving precisely the previously used 16-component operator. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
open scoped Kronecker
namespace AdS5CFT4.Moduli.RegulatedW
variable {κ:Type*}[Fintype κ][DecidableEq κ]
def posEmbed(p:S16×κ):S32×κ:=(Sum.inl p.1,p.2)
def posRestrict(A:Matrix (S32×κ) (S32×κ) ℂ):Matrix (S16×κ) (S16×κ) ℂ:=
 A.submatrix posEmbed posEmbed
lemma actual_restrict_pair(R:Curv κ):posRestrict (spinKernel fullPair R)=fSpin R:=by
 apply Matrix.ext;intro p q
 simp only [posRestrict,spinKernel,fSpin,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply]
 rfl
lemma actual_restrict_identity(K:Mode κ):posRestrict ((1:M32) ⊗ₖ K)=(1:M16) ⊗ₖ K:=by
 apply Matrix.ext;intro p q
 simp [posRestrict,posEmbed,Matrix.kroneckerMap_apply,Matrix.one_apply]
lemma restrict_sub(A B:Matrix (S32×κ) (S32×κ) ℂ):
 posRestrict (A-B)=posRestrict A-posRestrict B:=rfl
lemma restrict_smul(c:ℂ)(A:Matrix (S32×κ) (S32×κ) ℂ):
 posRestrict (c • A)=c • posRestrict A:=rfl
theorem actual_positive_weyl_square(D:I10→Mode κ):
 posRestrict (-(dirac D*dirac D))=fermionOp (-(∑i,D i*D i)) (curvOf D) 1:=by
 rw [actual_dirac_squared,restrict_sub,restrict_smul,actual_restrict_identity,actual_restrict_pair]
 unfold fermionOp fermionInsertion
 simp only [one_smul,sub_eq_add_neg,←neg_smul,neg_div]
#print axioms actual_positive_weyl_square
end AdS5CFT4.Moduli.RegulatedW
