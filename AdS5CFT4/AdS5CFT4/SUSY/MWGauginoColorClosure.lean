import AdS5CFT4.SUSY.MWGauginoClosure

/-! The local spinor-jet closure is lifted to the genuine
finite-color adjoint matrix fields using the earlier actual
deltaGauge and deltaGaugino definitions. The chirality and
Dirac equations are stated as original complex color-matrix
identities for all spinor entries. This is classical on-shell
closure in an arbitrary finite gauge rank, not quantum SYM. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWGaugino
open IIBSpin ClassicalSYM
abbrev Color(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev ColorJets(N:ℕ):=I10→S32→Color N
def colorComp{N:ℕ}(D:ColorJets N)(a b:Fin N):Jets:=fun i s=>D i s a b
def colorCurv{N:ℕ}(η:V32)(D:ColorJets N)(i j:I10):Color N:=
 deltaGauge η (D i) j-deltaGauge η (D j) i
def chiralJets{N:ℕ}(D:ColorJets N):Prop:=
 ∀i s,(∑t:S32,chirality s t • D i t)=D i s
def colorDirac{N:ℕ}(D:ColorJets N)(s:S32):Color N:=
 ∑i:I10,∑t:S32,(g10 i s t) • D i t

lemma gauge_entry{N:ℕ}(η:V32)(P:S32→Color N)(i:I10)(a b:Fin N):
 deltaGauge η P i a b=bil η (fun s=>P s a b) (chargeC*lowerGamma i):=by
 unfold deltaGauge bil
 simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
 change (η ᵥ* (chargeC*lowerGamma i)) ⬝ᵥ (fun s=>P s a b)=_
 exact (Matrix.dotProduct_mulVec _ _ _).symm
lemma curv_entry{N:ℕ}(η:V32)(D:ColorJets N)(i j:I10)(a b:Fin N):
 colorCurv η D i j a b=fChange η (colorComp D a b) i j:=by
 unfold colorCurv
 rw [Matrix.sub_apply,gauge_entry,gauge_entry,variation_coeff_actual]
 rfl
lemma gaugino_entry{N:ℕ}(ε:V32)(F:I10→I10→Color N)(s:S32)(a b:Fin N):
 deltaGaugino ε F s a b=deltaGaugino ε (fun i j=>F i j a b) s:=by
 simp only [deltaGaugino,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
lemma comp_chiral{N:ℕ}{D:ColorJets N}(h:chiralJets D)(a b:Fin N)(i:I10):
 chirality*ᵥ colorComp D a b i=colorComp D a b i:=by
 funext s
 have H:=congrArg (fun M:Color N=>M a b) (h i s)
 simpa [Matrix.mulVec,dotProduct,colorComp,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using H
lemma comp_dirac{N:ℕ}{D:ColorJets N}(h:∀s,colorDirac D s=0)(a b:Fin N):dirac (colorComp D a b)=0:=by
 funext s
 have H:=congrArg (fun M:Color N=>M a b) (h s)
 simpa [colorDirac,dirac,colorComp,Matrix.mulVec,dotProduct,Finset.sum_apply,
   Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using H

theorem actual_color_on_shell{N:ℕ}{ε η:V32}(he:chirality*ᵥ ε=ε)(hn:chirality*ᵥ η=η)
 (D:ColorJets N)(hd:chiralJets D)(eqn:∀s,colorDirac D s=0)(s:S32):
 deltaGaugino ε (colorCurv η D) s+deltaGaugino η (colorCurv ε D) s=
 ∑i:I10,velocity ε η i • D i s:=by
 ext a b
 rw [Matrix.add_apply,gaugino_entry,gaugino_entry]
 simp only [curv_entry,Matrix.sum_apply,Matrix.smul_apply]
 have E:=actual_bracket_on_shell he hn (colorComp D a b) (comp_chiral hd a b) (comp_dirac eqn a b) s
 simpa [Finset.sum_apply,Pi.smul_apply,colorComp] using E
#print axioms curv_entry
#print axioms comp_dirac
#print axioms actual_color_on_shell
end AdS5CFT4.SUSY.MWGaugino
