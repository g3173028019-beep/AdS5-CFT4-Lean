import AdS5CFT4.SUSY.SchurGaugeSimple
/-! Assemble the literal BRST-current Wick residue in the adjoint
free-field realization. Both the unexpanded double pole and its Taylor
simple pole vanish with the central cancellation; all single terms are
the exterior Jacobi and current/ghost mixed cancellation checked
independently. This is a local OPE-level nilpotency statement, not a
construction of the full completed VOA or its relative cohomology. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset
def totalCentral {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j:Fin D):ℝ:=
 gaugeWick eps false (adMat F i) (adMat F j)+literalCubic F i j
/-- Independent odd Taylor jet of the undifferentiated BRST ghost. -/
def cJet {D:ℕ}(a:Fin D):ExteriorAlgebra ℝ ((Fin D→ℝ)×(Fin D→ℝ)×(Fin D→ℝ)):=
 ExteriorAlgebra.ι ℝ (0,0,Pi.single a 1)
-- For the Taylor term, any assigned odd jet is sufficient since the
-- coefficient cancels before multiplying either ghost field.
def doubleResidue {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ):GAlg D:=
 ∑i,∑j,totalCentral F i j • (c0 i*c0 j)
def taylorResidue {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(derivGhost:Fin D→GAlg D):GAlg D:=
 ∑i,∑j,totalCentral F i j • (derivGhost i*c0 j)
def actualMatter {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(q:Fin D→Fin 2→ℝ)(i:Fin D):GAlg D:=
 algebraMap ℝ (GAlg D) (matterCurrent (adMat F i) q)
def firstResidue {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(q:Fin D→Fin 2→ℝ)
 (derivGhost:Fin D→GAlg D):GAlg D:=
 literalSimple F+
 (matterSimple F (actualMatter F q)+matterCross F (actualMatter F q)+matterCross F (actualMatter F q))+
 taylorResidue F derivGhost
theorem actual_double_zero {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,F a b c= -F b a c):doubleResidue F=0:=by
 have K(i j:Fin D):totalCentral F i j=0:=literal_central_cancel F H i j
 simp [doubleResidue,K]
theorem actual_taylor_zero {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,F a b c= -F b a c)(derivGhost:Fin D→GAlg D):taylorResidue F derivGhost=0:=by
 have K(i j:Fin D):totalCentral F i j=0:=literal_central_cancel F H i j
 simp [taylorResidue,K]
theorem all_singular_residues {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,F a b c= -F b a c)
 (Jac:∀i j k l,jj F i j k l+jj F j k i l+jj F k i j l=0)
 (q:Fin D→Fin 2→ℝ)(derivGhost:Fin D→GAlg D):
 doubleResidue F=0 ∧ firstResidue F q derivGhost=0 ∧
 ∀i j,posMatter (adMat F i) (adMat F j) q-negMatter (adMat F i) (adMat F j) q=
    ∑c,F i j c*matterCurrent (adMat F c) q:=by
 refine ⟨actual_double_zero F H,?_,fun i j=>actual_lie_current F H Jac i j q⟩
 unfold firstResidue
 rw [literal_simple_zero F H Jac,actual_cross_cancel,actual_taylor_zero F H];simp
theorem rank_two_brst(q:I→Fin 2→ℝ)(derivGhost:I→GAlg 3):
 doubleResidue fstr=0 ∧ firstResidue fstr q derivGhost=0:=by
  have K:=all_singular_residues fstr actual_adjoint_su2_skew actual_su2_jacobi q derivGhost
  exact ⟨K.1,K.2.1⟩
#print axioms all_singular_residues
#print axioms rank_two_brst
end AdS5CFT4.SUSY.Schur
