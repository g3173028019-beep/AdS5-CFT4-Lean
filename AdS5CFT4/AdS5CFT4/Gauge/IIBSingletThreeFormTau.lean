import AdS5CFT4.Gauge.IIBSingletThreeFormObstruction
/-! Actual scalar-source normalization in the same purely external
H₃,F₃ sector, following IIB equations (A3) arXiv:1905.06861.
Here fullNorm is the ordered index contraction, so H∧*F =
(fullNorm H F/3!)vol in the oriented metric. Frozen φ and χ
impose the separate equal-norm and mixed-norm conditions;
together with the internal Einstein constraint each real form
is null in the Lorentzian kinetic pairing. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBProduct

def dilatonSource {ι:Type*}[Fintype ι][DecidableEq ι](G:Matrix ι ι ℝ)(φ:ℝ)(H F:Form3 ι):ℝ:=
  (exp φ*fullNorm G F F-exp (-φ)*fullNorm G H H)/12
def axionSource {ι:Type*}[Fintype ι][DecidableEq ι](G:Matrix ι ι ℝ)(φ:ℝ)(H F:Form3 ι):ℝ:=
  -exp (-φ)*fullNorm G H F/6

def productTauWithFlux(A B:Patch)(x:XX)(φ χ:X→ℝ)(H F:Form3 I):Prop:=
  productLaplace A B φ x=exp (2*φ x.1)*productGradDot A B χ χ x+
     dilatonSource (productMetric A B x) (φ x.1) (lift3 H) (lift3 F) ∧
  productLaplace A B χ x+2*productGradDot A B φ χ x=
    axionSource (productMetric A B x) (φ x.1) (lift3 H) (lift3 F)
def externalTauWithFlux(A:Patch)(x:X)(φ χ:X→ℝ)(H F:Form3 I):Prop:=
  laplace A φ x=exp (2*φ x)*gradDot A χ χ x+dilatonSource (A.g x) (φ x) H F ∧
  laplace A χ x+2*gradDot A φ χ x=axionSource (A.g x) (φ x) H F

theorem true_tau_source_reduction(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    (φ χ:X→ℝ)(H F:Form3 I):
    productTauWithFlux A B x φ χ H F↔externalTauWithFlux A x.1 φ χ H F:=by
  unfold productTauWithFlux externalTauWithFlux
  rw [actual_scalar_laplacian A B φ x ha hb,actual_scalar_laplacian A B χ x ha hb,
    actual_gradient_dot A B χ χ x ha hb,actual_gradient_dot A B φ χ x ha hb]
  simp [dilatonSource,axionSource,productMetric,actual_external_norm (A.nonsingular _ ha) (B.nonsingular _ hb)]

theorem frozen_tau_flux_norms {ι:Type*}[Fintype ι][DecidableEq ι]
    (G:Matrix ι ι ℝ)(φ:ℝ)(H F:Form3 ι):
    (weightedNorm G φ H F=0∧dilatonSource G φ H F=0∧axionSource G φ H F=0) ↔
      fullNorm G H H=0∧fullNorm G F F=0∧fullNorm G H F=0:=by
  unfold weightedNorm dilatonSource axionSource
  have a:exp (-φ)≠0:=(exp_pos _).ne'
  have b:exp φ≠0:=(exp_pos _).ne'
  constructor
  · rintro ⟨Q,D,A⟩
    have X:exp (-φ)*fullNorm G H H=0:=by linarith only [Q,D]
    have Y:exp φ*fullNorm G F F=0:=by linarith only [Q,D]
    refine ⟨(mul_eq_zero.mp X).resolve_left a,(mul_eq_zero.mp Y).resolve_left b,?_⟩
    have Z:exp (-φ)*fullNorm G H F=0:=by linarith only [A]
    exact (mul_eq_zero.mp Z).resolve_left a
  · rintro ⟨h,f,hf⟩
    simp [h,f,hf]

#print axioms true_tau_source_reduction
#print axioms frozen_tau_flux_norms
end AdS5CFT4.Gauge.IIBProduct.ThreeForm
