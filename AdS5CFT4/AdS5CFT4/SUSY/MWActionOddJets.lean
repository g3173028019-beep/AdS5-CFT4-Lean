import AdS5CFT4.SUSY.ClassicalSYMFermionAction
import AdS5CFT4.SUSY.MWBianchiActual
/-! Genuine degree-one Grassmann gaugino variation with one
odd parameter generator e and arbitrary commuting spinor
coefficients ε. Coefficients of the actual covariant
curvature jet are evaluated in the original nonabelian
4d chart; the existing actual Bianchi theorem is reused.
Linearity in the odd parameter lets one subsequently
sum different parameter generators. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWAction
open IIBSpin ClassicalSYM MWBianchi AdS5CFT4.Gauge
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

def parameterColor(e:V)(F:Colour N ℂ):OddColor N V:=fun a b=>F a b • e
def oddCurvatureVariation(e:V)(ε:V32)(F:I10→I10→Colour N ℂ):OddSpin N V:=
 fun s a b=>deltaGaugino ε (fun j k=>F j k a b) s • e
def oddJetDirac(d:FermionJet N V):OddSpin N V:=∑i:I10,spinAct (g10 i) (d i)
def actualCurvJet{R:Type*}[CommRing R](p:Chart R)(C:Bosons N R)(eval:R→+*ℂ)
   :Jet (Colour N ℂ):=
 fun i j k => (coupled p C (labelEquiv i) (tensor p C (labelEquiv j) (labelEquiv k))).map eval
def oddDivergenceSource(e:V)(ε:V32)(T:Jet (Colour N ℂ)):OddSpin N V:=
 ∑i:I10,∑k:I10,fun s=> (sig10 i*((g10 k)*ᵥ ε) s) • parameterColor e (T i i k)

lemma oddJetDirac_point(e:V)(ε:V32)(T:Jet (Colour N ℂ))(s:S32)(a b:Fin N):
 oddJetDirac (fun i=>oddCurvatureVariation e ε (T i)) s a b=
 (∑i:I10,g10 i*ᵥ deltaJet ε (fun u v w=>T u v w a b) i) s • e:=by
 unfold oddJetDirac spinAct oddCurvatureVariation deltaJet
 simp only [Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.mulVec,dotProduct,smul_smul,Finset.sum_smul]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro t _
 change g10 i s t • (deltaGaugino ε (fun j k=>T i j k a b) t • e)=_
 rw [smul_smul]

lemma oddSource_point(e:V)(ε:V32)(T:Jet (Colour N ℂ))(s:S32)(a b:Fin N):
 oddDivergenceSource e ε T s a b=
 (divergence (fun i j k=>T i j k a b) *ᵥ ε) s • e:=by
 unfold oddDivergenceSource parameterColor divergence
 simp only [Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.sum_mulVec,Matrix.smul_mulVec,smul_smul,Finset.sum_smul]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro k _
 change (sig10 i*((g10 k)*ᵥ ε) s) • (T i i k a b • e)=_
 rw [smul_smul]
 apply congrArg (fun z:ℂ=>z • e)
 ring

theorem actual_odd_derivative_source{R:Type*}[CommRing R](p:Chart R)(C:Bosons N R)(eval:R→+*ℂ)
 (e:V)(ε:V32):oddJetDirac (fun i=>oddCurvatureVariation e ε (actualCurvJet p C eval i))=
 oddDivergenceSource e ε (actualCurvJet p C eval):=by
 funext s a b
 rw [oddJetDirac_point,oddSource_point]
 change (∑i:I10,g10 i*ᵥ deltaJet ε (colorJet p C eval a b) i) s • e=
 (divergence (colorJet p C eval a b)*ᵥ ε) s • e
 rw [actual_derivative_bridge p C eval a b ε]

def actualSpinPairRight(A:M32)(ψ:OddSpin N V):OddSpin N V→ₗ[ℂ] Grass ℂ V where
 toFun:=spinPair A ψ
 map_add':=spinPair_add_right A ψ
 map_smul' c Y:=spinPair_smul_right c A ψ Y

lemma spinPair_sum_right{I:Type*}[Fintype I](A:M32)(ψ:OddSpin N V)(d:I→OddSpin N V):
 spinPair A ψ (∑i:I,d i)=∑i:I,spinPair A ψ (d i):=
 map_sum (actualSpinPairRight A ψ) d Finset.univ

lemma kinetic_same(i:I10):kineticCoeff ℂ i=chargeC*g10 i:=by
 ext s t
 simp [kineticCoeff]
theorem actual_dirac_pair(ψ:OddSpin N V)(d:FermionJet N V):
 (∑i:I10,kineticPair (R:=ℂ) i ψ (d i))=spinPair chargeC ψ (oddJetDirac d):=by
 unfold oddJetDirac
 rw [spinPair_sum_right]
 apply Finset.sum_congr rfl;intro i _
 rw [spinPair_comp]
 unfold kineticPair
 rw [kinetic_same]
#print axioms actual_odd_derivative_source
#print axioms actual_dirac_pair
end AdS5CFT4.SUSY.MWAction
