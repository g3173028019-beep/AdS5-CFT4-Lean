import AdS5CFT4.SUSY.MWActionFieldEval
/-! Actual polynomial degree-two Grassmann coefficient of the
fermionic derivative variation equals the minus bosonic
Euler pairing for the original finite-colour gauge action.
No reconstruction from a postulated Ward identity. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MWAction
open IIBSpin ClassicalSYM AdS5CFT4.Gauge

abbrev kBoson:P4:=MvPolynomial.C (1/4:ℂ)
def metricWeight(j:Label):P4:=MvPolynomial.C (sig10 (labelEquiv.symm j))
def gaugeFieldDirection(ε:V32)(P:PF N)(j:Label):Colour N P4:=deltaGauge ε P (labelEquiv.symm j)
def gauginoFieldDirection(ε:V32)(B:Bosons N P4):PF N:=deltaGaugino ε (fieldCurvature pc B)

lemma metricWeight_actual:metricWeight=Gauge.weight (lorentzWeight (R:=P4)):=by
 funext j
 rcases j with μ|a
 · fin_cases μ <;>simp [metricWeight,lorentzWeight,Gauge.weight,labelEquiv,sig10]
 · fin_cases a <;>simp [metricWeight,lorentzWeight,Gauge.weight,labelEquiv,sig10]

lemma pair_sum_left_any{I:Type*}[Fintype I](A:I→Colour N P4)(B:Colour N P4):
 pair (∑i:I,A i) B=∑i:I,pair (A i) B:=by
 unfold pair
 simp [Finset.sum_mul,Matrix.trace_sum]
lemma kBoson_four:(4:P4)*kBoson=1:=by
 change (4:P4)*MvPolynomial.C (1/4:ℂ)=1
 rw [show (4:P4)=MvPolynomial.C (4:ℂ) by exact (map_ofNat MvPolynomial.C 4).symm,←map_mul]
 norm_num

def measuredFieldBulk(B:Bosons N P4)(ε:V32)(P:PF N):P4:=
 ∑i:I10,∑j:I10,MvPolynomial.C (sig10 i*sig10 j)*
   pair (coupled pc B (labelEquiv i) (fieldCurvature pc B i j)) (deltaGauge ε P j)
theorem actual_field_bulk(B:Bosons N P4)(ε:V32)(P:PF N):
 Gauge.bulk pc kBoson metricWeight B (gaugeFieldDirection ε P)=measuredFieldBulk B ε P:=by
 unfold Gauge.bulk Gauge.euler
 rw [kBoson_four,one_mul]
 simp_rw [pair_sum_left_any,pair_smul_left,smul_eq_mul,Finset.mul_sum]
 rw [Finset.sum_comm]
 have outer:=Equiv.sum_comp labelEquiv (fun i:Label=>∑j:Label,
     metricWeight j*(metricWeight i*pair (coupled pc B i (tensor pc B i j)) (gaugeFieldDirection ε P j)))
 rw [←outer]
 unfold measuredFieldBulk
 apply Finset.sum_congr rfl;intro i _
 have inner:=Equiv.sum_comp labelEquiv (fun j:Label=>
     metricWeight j*(metricWeight (labelEquiv i)*pair (coupled pc B (labelEquiv i) (tensor pc B (labelEquiv i) j)) (gaugeFieldDirection ε P j)))
 rw [←inner]
 apply Finset.sum_congr rfl;intro j _
 simp [metricWeight,fieldCurvature,gaugeFieldDirection,map_mul]
 ring

lemma eval_measured_bulk(x:Space→ℂ)(B:Bosons N P4)(ε:V32)(P:PF N):
 MvPolynomial.eval x (measuredFieldBulk B ε P)=
 ∑i:I10,∑j:I10,(sig10 i*sig10 j)*pair (actualCurvJet pc B (MvPolynomial.eval x) i i j)
   (deltaGauge ε (evalSpin x P) j):=by
 unfold measuredFieldBulk
 simp only [map_sum,map_mul,eval_C,eval_color_pair,eval_deltaGauge,evalColor]
 rfl

def fieldDerivativePair(B:Bosons N P4)(ε:V32)(P:PF N)(e θ:Fin 2):P4:=
 ∑i:I10,read2 e θ (kineticPair (R:=P4) i (taggedSpin θ P)
   (taggedSpin e (covField pc B (gauginoFieldDirection ε B) i)))

theorem actual_polynomial_derivative_bulk(B:Bosons N P4)(ε:V32)(P:PF N)(e θ:Fin 2)(h:e≠θ):
 fieldDerivativePair B ε P e θ= -Gauge.bulk pc kBoson metricWeight B (gaugeFieldDirection ε P):=by
 rw [actual_field_bulk]
 apply MvPolynomial.funext;intro x
 unfold fieldDerivativePair
 rw [map_neg,eval_measured_bulk,map_sum]
 simp_rw [eval_read_kinetic_reverse x e θ h]
 unfold gauginoFieldDirection
 simp_rw [eval_true_derivative,←actual_curvature_tag]
 rw [←map_sum,actual_Bianchi_bulk_pair pc B (MvPolynomial.eval x) (oddGenerator e) ε]
 rw [map_neg,read_bulk_tag e θ h]
#print axioms metricWeight_actual
#print axioms actual_field_bulk
#print axioms actual_polynomial_derivative_bulk
end AdS5CFT4.SUSY.MWAction
