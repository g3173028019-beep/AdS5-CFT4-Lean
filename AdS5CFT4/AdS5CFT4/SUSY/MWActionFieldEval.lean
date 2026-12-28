import AdS5CFT4.SUSY.MWActionFieldJets
import Mathlib.Algebra.MvPolynomial.Funext
/-! The actual ordinary polynomial coefficients of the two
Grassmann insertions are read by two Clifford contractions.
Evaluation on any four-dimensional point preserves these
literal trace coefficients and both spinor variations. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MWAction
open IIBSpin ClassicalSYM AdS5CFT4.Gauge
abbrev P4:=MvPolynomial Space ℂ
abbrev pc:Chart P4:=polynomialChart ℂ
abbrev PF(N:ℕ):=S32→Colour N P4
def evalColor(x:Space→ℂ)(A:Colour N P4):Colour N ℂ:=A.map (MvPolynomial.eval x)
def evalSpin(x:Space→ℂ)(P:PF N):S32→Colour N ℂ:=fun s=>evalColor x (P s)
lemma eval_color_pair(x:Space→ℂ)(A B:Colour N P4):
 MvPolynomial.eval x (pair A B)=pair (evalColor x A) (evalColor x B):=by
 simp [pair,evalColor,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.map_apply]
lemma eval_smulColor(x:Space→ℂ)(c:ℂ)(A:Colour N P4):
 evalColor x (c • A)=c • evalColor x A:=by
 ext i j
 change MvPolynomial.eval x (MvPolynomial.C c*A i j)=c* MvPolynomial.eval x (A i j)
 simp
lemma eval_sumColor{I:Type*}[Fintype I](x:Space→ℂ)(A:I→Colour N P4):
 evalColor x (∑i:I,A i)=∑i:I,evalColor x (A i):=by
 ext a b;simp [evalColor,Matrix.sum_apply,map_sum]
lemma eval_deltaGaugino(x:Space→ℂ)(ε:V32)(F:I10→I10→Colour N P4)(s:S32):
 evalColor x (deltaGaugino ε F s)=deltaGaugino ε (fun j k=>evalColor x (F j k)) s:=by
 unfold deltaGaugino
 simp_rw [eval_sumColor,eval_smulColor]
lemma eval_deltaGauge(x:Space→ℂ)(ε:V32)(P:PF N)(i:I10):
 evalColor x (deltaGauge ε P i)=deltaGauge ε (evalSpin x P) i:=by
 unfold deltaGauge evalSpin
 simp_rw [eval_sumColor,eval_smulColor]

lemma eval_evenSpinPair(x:Space→ℂ)(A:M32)(P Q:PF N):
 MvPolynomial.eval x (evenSpinPair (A.map (algebraMap ℂ P4)) P Q)=
 evenSpinPair A (evalSpin x P) (evalSpin x Q):=by
 unfold evenSpinPair
 simp only [map_sum,map_mul,Matrix.map_apply,eval_color_pair,evalSpin]
 simp
lemma eval_read_kinetic_reverse(x:Space→ℂ)(e θ:Fin 2)(h:e≠θ)(i:I10)(P Q:PF N):
 MvPolynomial.eval x (read2 e θ (kineticPair (R:=P4) i (taggedSpin θ P) (taggedSpin e Q)))=
 read2 e θ (kineticPair (R:=ℂ) i (taggedSpin θ (evalSpin x P)) (taggedSpin e (evalSpin x Q))):=by
 unfold kineticPair
 rw [actual_tag_spin_reverse e θ h,actual_tag_spin_reverse e θ h,map_neg,kinetic_same]
 exact congrArg Neg.neg (eval_evenSpinPair x (chargeC*g10 i) P Q)

def oddGenerator(e:Fin 2):CoeffOdd ℂ (Fin 2):=fun j=>if j=e then 1 else 0
lemma parameterColor_tag(e:Fin 2)(A:Colour N ℂ):
 parameterColor (oddGenerator e) A=taggedColor e A:=by
 funext a b k;by_cases h:k=e <;>simp [oddGenerator,parameterColor,taggedColor,h]
lemma tag_smul_complex(e:Fin 2)(c:ℂ)(A:Colour N ℂ):
 taggedColor e (c • A)=c • taggedColor e A:=by
 funext a b k;by_cases h:k=e <;>simp [taggedColor,h]
lemma tag_sum_complex{I:Type*}[Fintype I](e:Fin 2)(A:I→Colour N ℂ):
 taggedColor e (∑i:I,A i)=∑i:I,taggedColor e (A i):=by
 funext a b k;by_cases h:k=e <;>simp [taggedColor,h,Matrix.sum_apply,Finset.sum_apply]
lemma tag_deltaGauge(ε:V32)(θ:Fin 2)(P:S32→Colour N ℂ)(i:I10):
 deltaGauge ε (taggedSpin θ P) i=taggedColor θ (deltaGauge ε P i):=by
 unfold deltaGauge taggedSpin
 simp_rw [tag_sum_complex,tag_smul_complex]
lemma actual_curvature_tag(e:Fin 2)(ε:V32)(F:I10→I10→Colour N ℂ):
 oddCurvatureVariation (oddGenerator e) ε F=taggedSpin e (deltaGaugino ε F):=by
 funext s a b k
 unfold oddCurvatureVariation taggedSpin taggedColor deltaGaugino oddGenerator
 by_cases h:k=e <;>simp [h,Matrix.sum_apply,Matrix.smul_apply]

lemma read_bulk_tag(e θ:Fin 2)(h:e≠θ)(ε:V32)(P:S32→Colour N ℂ)(T:MWBianchi.Jet (Colour N ℂ)):
 read2 e θ (bulkPair (oddGenerator e) ε (taggedSpin θ P) T)=
 ∑i:I10,∑k:I10,(sig10 i*sig10 k)*pair (T i i k) (deltaGauge ε P k):=by
 simp only [bulkPair,map_sum,map_smul,parameterColor_tag,tag_deltaGauge,tag_read_forward e θ h,smul_eq_mul]

lemma actual_polynomial_constants:∀μ (z:ℂ),pc.partialD μ (algebraMap ℂ P4 z)=0:=by
 intro μ z;change MvPolynomial.pderiv μ (MvPolynomial.C z)=0;simp
lemma eval_true_derivative(x:Space→ℂ)(B:Bosons N P4)(ε:V32)(i:I10):
 evalSpin x (covField pc B (deltaGaugino ε (fieldCurvature pc B)) i)=
 deltaGaugino ε (actualCurvJet pc B (MvPolynomial.eval x) i):=by
 funext s
 unfold evalSpin
 rw [actual_derivative_deltaGaugino pc B ε actual_polynomial_constants i s,eval_deltaGaugino]
 rfl
#print axioms actual_curvature_tag
#print axioms eval_read_kinetic_reverse
#print axioms read_bulk_tag
#print axioms eval_true_derivative
end AdS5CFT4.SUSY.MWAction
