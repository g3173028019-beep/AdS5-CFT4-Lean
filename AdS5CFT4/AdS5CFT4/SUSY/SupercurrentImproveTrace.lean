import AdS5CFT4.SUSY.SupercurrentImproveDirac
/-! Improved conformal supercurrent from the actual
ten-dimensional canonical current, selected N=4 convention.
With canonical coefficient 1/2 on F ΓΓ Γ^μ ψ the improvement
is −2/3 ∂ν Tr(Φ_I Γ^I Γ^{μν} ψ). The scalar commutator
piece cancels only using the genuine interacting Dirac equation,
not by dropping the Yukawa term. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin AdS5CFT4.Gauge MWGaugino
variable {N:ℕ}

def improvementJet(F:I10→I10→Colour N ℂ)(Φ:ScalarLabel→Colour N ℂ)
 (P:ColorSpin N)(D:ColorJets N)(ν:Space)(a:ScalarLabel):V32:=
 traceSpin (F (extIndex ν) (intIndex a)) P+traceSpin (Φ a) (D (extIndex ν))
def improvementCurrent(F:I10→I10→Colour N ℂ)(Φ:ScalarLabel→Colour N ℂ)
 (P:ColorSpin N)(D:ColorJets N)(μ:Space):V32:=
 (-2/3:ℂ) • ∑ν:Space,∑a:ScalarLabel,
    (g10 (intIndex a)*twoGamma (extIndex μ) (extIndex ν))*ᵥ improvementJet F Φ P D ν a

theorem actual_improved_trace(F:I10→I10→Colour N ℂ)(Φ:ScalarLabel→Colour N ℂ)(P:ColorSpin N)(D:ColorJets N):
 gammaTrace (improvementCurrent F Φ P D)=
 (-2:ℂ) • (mixedSpin F P+scalarDerivativeSpin Φ D):=by
 unfold gammaTrace improvementCurrent
 simp only [Matrix.mulVec_smul,Matrix.mulVec_sum,Matrix.mulVec_mulVec,←mul_assoc,←Finset.smul_sum]
 have H:(∑μ:Space,∑ν:Space,∑a:ScalarLabel,
    (lowerGamma (extIndex μ)*g10 (intIndex a)*twoGamma (extIndex μ) (extIndex ν))*ᵥ improvementJet F Φ P D ν a)=
   ∑ν:Space,∑a:ScalarLabel,
     (∑μ:Space,lowerGamma (extIndex μ)*g10 (intIndex a)*twoGamma (extIndex μ) (extIndex ν))*ᵥ improvementJet F Φ P D ν a:=by
  simp_rw [Matrix.sum_mulVec]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro ν _
  rw [Finset.sum_comm]
 rw [H]
 simp_rw [actual_improvement_trace,Matrix.smul_mulVec,←Finset.smul_sum]
 unfold improvementJet mixedSpin scalarDerivativeSpin
 simp only [Matrix.mulVec_add,Finset.sum_add_distrib]
 module
def conformalCurrent(F:I10→I10→Colour N ℂ)(Φ:ScalarLabel→Colour N ℂ)(P:ColorSpin N)(D:ColorJets N)(μ:Space):V32:=
 canonicalCurrent F P μ+improvementCurrent F Φ P D μ

theorem actual_gamma_trace_free(F:I10→I10→Colour N ℂ)(Φ:ScalarLabel→Colour N ℂ)(P:ColorSpin N)(D:ColorJets N)
 (sk:∀i j,F j i= -F i j)(diag:∀i,F i i=0)
 (eom:∀s,colorDirac D s=0)
 (inner:∀b s,D (intIndex b) s=bracket (Φ b) (P s))
 (ff:∀a b,F (intIndex a) (intIndex b)=bracket (Φ a) (Φ b)):
 gammaTrace (conformalCurrent F Φ P D)=0:=by
 unfold gammaTrace conformalCurrent
 simp only [Matrix.mulVec_add,Finset.sum_add_distrib]
 change gammaTrace (canonicalCurrent F P)+gammaTrace (improvementCurrent F Φ P D)=_
 rw [actual_canonical_trace F P sk diag,actual_improved_trace,
   actual_scalar_derivative_trace Φ F P D eom inner ff]
 module
#print axioms actual_improved_trace
#print axioms actual_gamma_trace_free
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
