import AdS5CFT4.Gauge.IIBSingletThreeFormStress
import AdS5CFT4.Gauge.IIBUniversalTau
import AdS5CFT4.Gauge.IIBKKTensorRR
/-! A purely external 3-form does not generically fit the fixed
round S5 nonlinear Einstein ansatz. Even after allowing arbitrary
external metric and axio-dilaton, the original internal Einstein
equation requires its weighted Lorentzian full norm to vanish.
This is a scalar constraint, NOT a claim every nonzero Lorentzian
three-form is excluded (null/canceling fluxes can give zero). -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBProduct
open AdS5CFT4.Gauge.IIBLinear.GL (coordinateRR)

def trueProductEinstein3(A B:Patch)(x:XX)(L:ℝ)(φ χ:X→ℝ)(H F:Form3 I):Prop:=
  ∀i j:J,productRicci A B x i j=coordinateRR (A.g x.1) (B.g x.2) L i j+
    tenTauStress φ χ x i j+traceReversed (productMetric A B x) (φ x.1) (lift3 H) (lift3 F) i j

def externalEquation(A:Patch)(x:X)(L:ℝ)(φ χ:X→ℝ)(H F:Form3 I):Prop:=
  ∀i j:I,ricci A x i j= -(4/L^2)*A.g x i j+
    tauStress φ χ x i j+traceReversed (A.g x) (φ x) H F i j

theorem actual_internal_compatibility (s:M)(sn:s.det≠0)(L Q:ℝ):
    (∀i j:I,(4/L^2)*s i j=(4/L^2)*s i j-Q*s i j/48) ↔ Q=0:=by
  constructor
  · intro h
    by_contra q0
    have Z:s=0:=by
      ext i j
      have P:=h i j
      have K:Q*s i j=0:=by linarith only [P]
      exact (mul_eq_zero.mp K).resolve_left q0
    exact sn (by rw [Z,Matrix.det_zero])
  · rintro rfl i j
    ring

theorem fixed_sphere_Einstein_iff(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    (L:ℝ)(sphere:internalEinstein B x.2 L)(φ χ:X→ℝ)(H F:Form3 I):
    trueProductEinstein3 A B x L φ χ H F ↔ externalEquation A x.1 L φ χ H F ∧
      weightedNorm (A.g x.1) (φ x.1) H F=0:=by
  have S:=actual_stress_split (A.nonsingular _ ha) (B.nonsingular _ hb) (φ x.1) H F
  unfold trueProductEinstein3 externalEquation
  simp_rw [actual_product_Ricci A B x ha hb,actual_tau_source_split,productMetric]
  change (∀i j:J,block (ricci A x.1) (ricci B x.2) i j=coordinateRR (A.g x.1) (B.g x.2) L i j+
    block (tauStress φ χ x.1) 0 i j+(fun i j=>traceReversed (block (A.g x.1) (B.g x.2)) (φ x.1) (lift3 H) (lift3 F) i j) i j) ↔ _
  rw [S]
  constructor
  · intro h
    refine ⟨?_,(actual_internal_compatibility (B.g x.2) (B.nonsingular _ hb) L _).mp ?_⟩
    · intro i j
      simpa [coordinateRR,block,Matrix.smul_apply,smul_eq_mul] using h (.inl i) (.inl j)
    · intro i j
      have R:=h (.inr i) (.inr j)
      have T:=congrArg (fun A:M=>A i j) sphere
      simp only [Matrix.smul_apply,smul_eq_mul] at T
      change ricci B x.2 i j=_ at T
      rw [coordinateRR] at R
      simp only [block,Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul,add_zero,neg_mul] at R
      rw [T] at R
      linear_combination R
  · rintro ⟨h,Q⟩ i j
    rw [Q,zero_div,neg_zero,zero_smul]
    cases i with
    | inl i=>cases j with
      | inl j=>simpa [coordinateRR,block,Matrix.smul_apply,smul_eq_mul] using h i j
      | inr j=>simp [coordinateRR,block]
    | inr i=>cases j with
      | inl j=>simp [coordinateRR,block]
      | inr j=>
        have T:=congrArg (fun A:M=>A i j) sphere
        simpa [coordinateRR,block,Matrix.smul_apply,smul_eq_mul] using T

theorem actual_three_form_obstruction(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    (L:ℝ)(sphere:internalEinstein B x.2 L)(φ χ:X→ℝ)(H F:Form3 I)
    (invalid:weightedNorm (A.g x.1) (φ x.1) H F≠0):
    ¬trueProductEinstein3 A B x L φ χ H F:=by
  rw [fixed_sphere_Einstein_iff A B x ha hb L sphere φ χ]
  exact fun h=>invalid h.2

#print axioms fixed_sphere_Einstein_iff
#print axioms actual_three_form_obstruction
end AdS5CFT4.Gauge.IIBProduct.ThreeForm
