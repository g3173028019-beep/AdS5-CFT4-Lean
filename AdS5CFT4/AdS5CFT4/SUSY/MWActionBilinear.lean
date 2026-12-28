import AdS5CFT4.SUSY.MWActionOddJets
import AdS5CFT4.SUSY.MWCubicColor
/-! The exact relative sign of the two linear-in-gaugino
Euler pairings, from the literal exterior odd trace.
No use of commuting spinor components for the two odd fields.
The normalized boson density has +1/4 Tr(F²), and the
fermion density −1/2 ψ^T CΓ Dψ in this convention. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWAction
open IIBSpin ClassicalSYM MWBianchi AdS5CFT4.Gauge MWCubic
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

def raisedGauge(ε:V32)(ψ:OddSpin N V)(k:I10):OddColor N V:=
 ∑s:S32,(ε ᵥ* (chargeC*g10 k)) s • ψ s
lemma actual_lower_gauge(ε:V32)(ψ:OddSpin N V)(k:I10):
 deltaGauge ε ψ k=sig10 k • raisedGauge ε ψ k:=by
 unfold deltaGauge raisedGauge lowerGamma
 rw [mul_smul_comm,Matrix.vecMul_smul]
 simp [Finset.smul_sum,Pi.smul_apply,smul_smul]
lemma raised_read(ε:V32)(ψ:OddSpin N V)(k:I10):
 raisedGauge ε ψ k=sig10 k • deltaGauge ε ψ k:=by
 rw [actual_lower_gauge,smul_smul,sig_sq,one_smul]

lemma actual_pair_single(e:V)(ε:V32)(ψ:OddSpin N V)(F:Colour N ℂ)(k:I10):
 spinPair chargeC ψ (fun s=>((g10 k)*ᵥ ε) s • parameterColor e F)=
 -oddTrace (parameterColor e F) (raisedGauge ε ψ k):=by
 let Q:=parameterColor e F
 unfold spinPair raisedGauge
 rw [oddTrace_sum_right]
 simp only [oddTrace_smul_right,smul_smul,←Finset.sum_smul,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro s _
 have H:∑t:S32,chargeC s t*((g10 k)*ᵥ ε) t=(ε ᵥ* (chargeC*g10 k)) s:=by
  change (chargeC *ᵥ ((g10 k)*ᵥ ε)) s=_
  rw [Matrix.mulVec_mulVec,←Matrix.vecMul_transpose,single_symm]
 rw [H,oddTrace_swap (R:=ℂ) (ψ s) Q,smul_neg]

def bulkPair(e:V)(ε:V32)(ψ:OddSpin N V)(T:Jet (Colour N ℂ)):Grass ℂ V:=
 ∑i:I10,∑k:I10,(sig10 i*sig10 k) •
   oddTrace (parameterColor e (T i i k)) (deltaGauge ε ψ k)

theorem actual_divergence_pair(e:V)(ε:V32)(ψ:OddSpin N V)(T:Jet (Colour N ℂ)):
 spinPair chargeC ψ (oddDivergenceSource e ε T)= -bulkPair e ε ψ T:=by
 unfold oddDivergenceSource bulkPair
 simp_rw [spinPair_sum_right,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro k _
 have E:(fun s:S32=>(sig10 i*((g10 k)*ᵥ ε) s) • parameterColor e (T i i k))=
   sig10 i • (fun s:S32=>((g10 k)*ᵥ ε) s • parameterColor e (T i i k)):=by
  funext s;rw [Pi.smul_apply,smul_smul]
 rw [E,spinPair_smul_right,actual_pair_single,raised_read,oddTrace_smul_right,smul_neg,smul_smul]

theorem actual_Bianchi_bulk_pair{R:Type*}[CommRing R](p:Chart R)(C:Bosons N R)(eval:R→+*ℂ)
 (e:V)(ε:V32)(ψ:OddSpin N V):
 (∑i:I10,kineticPair (R:=ℂ) i ψ (oddCurvatureVariation e ε (actualCurvJet p C eval i)))=
 -bulkPair e ε ψ (actualCurvJet p C eval):=by
 rw [actual_dirac_pair,actual_odd_derivative_source,actual_divergence_pair]

/-- Genuine degree-two gauge direction: multiplication by
the exterior parameter, not a scalar formal variation. -/
def gaugeEvenVariation(e:V)(ε:V32)(ψ:OddSpin N V)(k:I10):Mat N V:=
 leftE e (oddEmbed (deltaGauge ε ψ k))
lemma parameterColor_embed(e:V)(F:Colour N ℂ):
 oddEmbed (parameterColor e F)=leftE e (evenEmbed F):=by
 ext i j
 simp only [oddEmbed,parameterColor,leftE,evenEmbed,Matrix.map_apply,iota,map_smul]
 rw [Algebra.smul_def]
 exact Algebra.commutes _ _
lemma even_mul_leftE(e:V)(F:Colour N ℂ)(X:Mat N V):
 evenEmbed F*leftE e X=leftE e (evenEmbed F*X):=by
 ext a b
 simp only [Matrix.mul_apply,evenEmbed,Matrix.map_apply,leftE,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro k _
 rw [←mul_assoc,Algebra.commutes (F a k),mul_assoc]
theorem measured_bulk_trace(e:V)(ε:V32)(ψ:OddSpin N V)(T:Jet (Colour N ℂ)):
 bulkPair e ε ψ T=∑i:I10,∑k:I10,(sig10 i*sig10 k) •
   Matrix.trace (evenEmbed (T i i k)*gaugeEvenVariation e ε ψ k):=by
 unfold bulkPair gaugeEvenVariation
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro k _
 unfold oddTrace
 rw [parameterColor_embed,left_mul,even_mul_leftE]
#print axioms actual_Bianchi_bulk_pair
#print axioms measured_bulk_trace
end AdS5CFT4.SUSY.MWAction
