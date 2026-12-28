import AdS5CFT4.SUSY.MWActionVariation
import AdS5CFT4.SUSY.ClassicalSYMFermionJet
/-! Return from the pointwise actual Grassmann kinetic proof
to genuine polynomial-coordinate fields. Odd coefficient
vectors are individually tagged with their generator. This
is the actual covariant derivative, not an assumed jet of
the supersymmetry variation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWAction
open IIBSpin ClassicalSYM AdS5CFT4.Gauge

section Coeff
variable {R:Type*}[CommRing R][Algebra ℂ R]{K:Type*}[DecidableEq K]{N:ℕ}
def taggedColor(k:K)(A:Colour N R):OddColor N (CoeffOdd R K):=fun i j l=>if l=k then A i j else 0
def taggedSpin(k:K)(P:S32→Colour N R):OddSpin N (CoeffOdd R K):=fun s=>taggedColor k (P s)
lemma tag_jet(p:Chart R)(μ:Space)(k:K)(A:Colour N R):
 jetOdd p μ (taggedColor k A)=taggedColor k (entryD p μ A):=by
 funext i j l;by_cases h:l=k <;>simp [jetOdd,taggedColor,h,entryD_apply]
lemma tag_comm(k:K)(B A:Colour N R):
 oddComm B (taggedColor k A)=taggedColor k (bracket B A):=by
 funext i j l
 by_cases h:l=k <;>simp [oddComm,leftOdd,rightOdd,taggedColor,h,bracket,Matrix.mul_apply,mul_comm]
lemma tag_add(k:K)(A B:Colour N R):
 taggedColor k (A+B)=taggedColor k A+taggedColor k B:=by
 funext i j l;by_cases h:l=k <;>simp [taggedColor,h]
lemma tag_zero(k:K):taggedColor k (0:Colour N R)=0:=by funext i j l;simp [taggedColor]

def covField(p:Chart R)(B:Bosons N R)(P:S32→Colour N R)(i:I10)(s:S32):Colour N R:=
 coupled p B (labelEquiv i) (P s)
theorem actual_tag_covJet(p:Chart R)(B:Bosons N R)(P:S32→Colour N R)(k:K)(i:I10):
 covJet B (taggedSpin k P) (reducedJet p (taggedSpin k P)) i=
 taggedSpin k (covField p B P i):=by
 funext s
 unfold covJet reducedJet adjointOdd taggedSpin covField
 simp only [Pi.add_apply]
 rw [tag_comm]
 cases h:labelEquiv i with
 | inl μ=>simp only [Sum.elim_inl,jetSpin,tag_jet,←tag_add,coupled,slotD]
 | inr a=>simp [coupled,slotD,tag_zero]

lemma tag_read_forward(e θ:K)(ne:e≠θ)(A B:Colour N R):
 read2 e θ (oddTrace (taggedColor e A) (taggedColor θ B))=pair A B:=by
 simp [oddTrace,Matrix.trace,Matrix.diag,Matrix.mul_apply,oddEmbed,read2_wedge,taggedColor,ne,Ne.symm ne,pair]
lemma tag_read_reverse(e θ:K)(ne:e≠θ)(A B:Colour N R):
 read2 e θ (oddTrace (taggedColor θ A) (taggedColor e B))= -pair A B:=by
 rw [oddTrace_swap (R:=R),map_neg,tag_read_forward e θ ne,pair_symm]

def evenSpinPair(A:SpinMat R)(P Q:S32→Colour N R):R:=
 ∑s:S32,∑t:S32,A s t*pair (P s) (Q t)
lemma actual_tag_spin_read(e θ:K)(ne:e≠θ)(A:SpinMat R)(P Q:S32→Colour N R):
 read2 e θ (spinPair A (taggedSpin e P) (taggedSpin θ Q))=evenSpinPair A P Q:=by
 simp [spinPair,taggedSpin,evenSpinPair,tag_read_forward e θ ne,smul_eq_mul]
lemma actual_tag_spin_reverse(e θ:K)(ne:e≠θ)(A:SpinMat R)(P Q:S32→Colour N R):
 read2 e θ (spinPair A (taggedSpin θ P) (taggedSpin e Q))= -evenSpinPair A P Q:=by
 simp only [spinPair,taggedSpin,map_sum,map_smul,tag_read_reverse e θ ne,smul_eq_mul,mul_neg,Finset.sum_neg_distrib,evenSpinPair]

lemma coupled_complex(p:Chart R)(B:Bosons N R)(i:Label)(c:ℂ)(A:Colour N R)
 (const:∀μ z,p.partialD μ (algebraMap ℂ R z)=0):
 coupled p B i (c • A)=c • coupled p B i A:=by
 rw [←IsScalarTower.algebraMap_smul R c A,←IsScalarTower.algebraMap_smul R c (coupled p B i A)]
 exact coupled_smul_const p B i _ (fun μ=>const μ c) A
lemma coupled_sum_any{I:Type*}[Fintype I](p:Chart R)(B:Bosons N R)(i:Label)(A:I→Colour N R):
 coupled p B i (∑j:I,A j)=∑j:I,coupled p B i (A j):=
 map_sum (coupledAdd p B i) A Finset.univ
def fieldCurvature(p:Chart R)(B:Bosons N R)(i j:I10):Colour N R:=
 tensor p B (labelEquiv i) (labelEquiv j)
theorem actual_derivative_deltaGaugino(p:Chart R)(B:Bosons N R)(ε:V32)
 (const:∀μ z,p.partialD μ (algebraMap ℂ R z)=0)(i:I10)(s:S32):
 covField p B (deltaGaugino ε (fieldCurvature p B)) i s=
 deltaGaugino ε (fun j k=>coupled p B (labelEquiv i) (fieldCurvature p B j k)) s:=by
 unfold covField deltaGaugino
 rw [coupled_sum_any]
 apply Finset.sum_congr rfl;intro j _
 rw [coupled_sum_any]
 apply Finset.sum_congr rfl;intro k _
 exact coupled_complex p B (labelEquiv i) _ _ const
theorem actual_derivative_deltaGauge(p:Chart R)(B:Bosons N R)(ε:V32)(P:S32→Colour N R)
 (const:∀μ z,p.partialD μ (algebraMap ℂ R z)=0)(i j:I10):
 coupled p B (labelEquiv i) (deltaGauge ε P j)=deltaGauge ε (covField p B P i) j:=by
 unfold deltaGauge covField
 rw [coupled_sum_any]
 apply Finset.sum_congr rfl;intro s _
 exact coupled_complex p B (labelEquiv i) _ _ const
end Coeff
#print axioms actual_tag_covJet
#print axioms actual_tag_spin_read
#print axioms actual_derivative_deltaGaugino
#print axioms actual_derivative_deltaGauge
end AdS5CFT4.SUSY.MWAction
