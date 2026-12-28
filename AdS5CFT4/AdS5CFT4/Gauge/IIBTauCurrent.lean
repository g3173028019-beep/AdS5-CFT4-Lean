import AdS5CFT4.Gauge.IIBUniversalTau
import AdS5CFT4.Gauge.IIBEinsteinReduction
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! Canonical axion--dilaton scalar equations in the five-dimensional
Einstein frame. The conserved axion current uses the actual derivative
of e^(2φ) dχ, not a merely rewritten symbolic wave coefficient.
The scalar source is genuinely trace-reversed into its canonical
two-derivative stress, with cosmological term Λ=-6/L². -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Matrix Real Filter
open scoped BigOperators Topology

def weightedAxionHess(A:Patch)(φ χ:X→ℝ)(x:X)(i j:I):ℝ:=
  deriv (fun t=>Real.exp (2*φ (shift x i t))*gradPart χ (shift x i t) j) 0-
    ∑k:I,connection A x k i j*(Real.exp (2*φ x)*gradPart χ x k)

theorem actual_axion_weighted_hess(A:Patch)(φ χ:X→ℝ)(x:X)(i j:I)
    (hφ:DifferentiableAt ℝ (fun t=>φ (shift x i t)) 0)
    (hχ:DifferentiableAt ℝ (fun t=>gradPart χ (shift x i t) j) 0):
    weightedAxionHess A φ χ x i j=Real.exp (2*φ x)*
      (hess A χ x i j+2*gradPart φ x i*gradPart χ x j):=by
  have P:HasDerivAt (fun t=>φ (shift x i t)) (gradPart φ x i) 0:=hφ.hasDerivAt
  have C:HasDerivAt (fun t=>gradPart χ (shift x i t) j) (dGrad χ x i j) 0:=hχ.hasDerivAt
  have B:HasDerivAt (fun t=>Real.exp (2*φ (shift x i t)))
      (Real.exp (2*φ x)*(2*gradPart φ x i)) 0:=by
    have J:=(P.const_mul 2).exp
    rw [shift_zero] at J
    exact J
  have K:=(B.fun_mul C).deriv
  rw [shift_zero] at K
  unfold weightedAxionHess hess
  rw [K]
  rw [mul_add,mul_sub,Finset.mul_sum]
  have S:(∑k:I,connection A x k i j*(Real.exp (2*φ x)*gradPart χ x k))=
      ∑k:I,Real.exp (2*φ x)*(connection A x k i j*gradPart χ x k):=by
    apply Finset.sum_congr rfl;intro k _;ring
  rw [S]
  ring

def axionCurrentDiv(A:Patch)(φ χ:X→ℝ)(x:X):ℝ:=
  ∑i:I,∑j:I,(A.g x)⁻¹ i j*weightedAxionHess A φ χ x i j

theorem actual_axion_current_equation(A:Patch)(φ χ:X→ℝ)(x:X)
    (hφ:∀i,DifferentiableAt ℝ (fun t=>φ (shift x i t)) 0)
    (hχ:∀i j,DifferentiableAt ℝ (fun t=>gradPart χ (shift x i t) j) 0):
    axionCurrentDiv A φ χ x=Real.exp (2*φ x)*(laplace A χ x+2*gradDot A φ χ x):=by
  unfold axionCurrentDiv laplace gradDot
  simp_rw [actual_axion_weighted_hess A φ χ x _ _ (hφ _) (hχ _ _)]
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _
  ring

theorem axion_divergence_iff(A:Patch)(φ χ:X→ℝ)(x:X)
    (hφ:∀i,DifferentiableAt ℝ (fun t=>φ (shift x i t)) 0)
    (hχ:∀i j,DifferentiableAt ℝ (fun t=>gradPart χ (shift x i t) j) 0):
    axionCurrentDiv A φ χ x=0 ↔ laplace A χ x+2*gradDot A φ χ x=0:=by
  rw [actual_axion_current_equation A φ χ x hφ hχ]
  exact mul_eq_zero_iff_left (Real.exp_pos _).ne'

def tauKineticTrace(A:Patch)(φ χ:X→ℝ)(x:X):ℝ:=
  (gradDot A φ φ x+Real.exp (2*φ x)*gradDot A χ χ x)/2
theorem actual_tau_trace(A:Patch)(φ χ:X→ℝ)(x:X):
    ((A.g x)⁻¹*tauStress φ χ x).trace=tauKineticTrace A φ χ x:=by
  unfold Matrix.trace Matrix.diag tauKineticTrace gradDot
  simp only [Matrix.mul_apply,tauStress]
  have H(i j:I):(A.g x)⁻¹ i j*
      ((gradPart φ x j*gradPart φ x i+Real.exp (2*φ x)*gradPart χ x j*gradPart χ x i)/2)=
      ((A.g x)⁻¹ i j*gradPart φ x i*gradPart φ x j)/2+
        Real.exp (2*φ x)*((A.g x)⁻¹ i j*gradPart χ x i*gradPart χ x j)/2:=by ring
  simp_rw [H,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
  ring

theorem tau_scalar_curvature(A:Patch)(x:X)(ha:x∈A.U){L:ℝ}(lp:0<L)(φ χ:X→ℝ)
    (h:externalEinsteinTau A x L φ χ):
    scalar A x=-(20/L^2)+tauKineticTrace A φ χ x:=by
  rw [scalar_as_trace]
  change ((A.g x)⁻¹*Matrix.of (ricci A x)).trace=_
  rw [h,mul_add,Matrix.trace_add,trace_scaled_metric A x ha,actual_tau_trace]
  ring

def canonicalStressEquation(A:Patch)(x:X)(L:ℝ)(φ χ:X→ℝ):Prop:=
  Matrix.of (ricci A x)=
    (scalar A x/2+6/L^2-tauKineticTrace A φ χ x/2:ℝ)•A.g x+tauStress φ χ x

theorem canonical_trace_reversal(A:Patch)(x:X)(ha:x∈A.U){L:ℝ}(lp:0<L)(φ χ:X→ℝ):
    externalEinsteinTau A x L φ χ ↔ canonicalStressEquation A x L φ χ:=by
  constructor
  · intro h
    unfold canonicalStressEquation
    have S:=tau_scalar_curvature A x ha lp φ χ h
    have C:scalar A x/2+6/L^2-tauKineticTrace A φ χ x/2=-(4/L^2):=by rw [S];ring
    rw [C]
    exact h
  · intro h
    unfold canonicalStressEquation at h
    have Q:=congrArg (fun R:M=>((A.g x)⁻¹*R).trace) h
    rw [mul_add,Matrix.trace_add,trace_scaled_metric A x ha,actual_tau_trace] at Q
    have T:scalar A x=5*(scalar A x/2+6/L^2-tauKineticTrace A φ χ x/2)+tauKineticTrace A φ χ x:=by
      rw [scalar_as_trace]
      exact Q
    have S:scalar A x= -(20/L^2)+tauKineticTrace A φ χ x:=by
      field_simp [lp.ne'] at T ⊢
      linarith
    have C:scalar A x/2+6/L^2-tauKineticTrace A φ χ x/2=-(4/L^2):=by rw [S];ring
    unfold externalEinsteinTau
    rw [h,C]

#print axioms actual_axion_weighted_hess
#print axioms axion_divergence_iff
#print axioms actual_tau_trace
#print axioms canonical_trace_reversal
end AdS5CFT4.Gauge.IIBProduct
