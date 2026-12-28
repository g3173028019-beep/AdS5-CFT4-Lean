import AdS5CFT4.Perturbative.QSCGammaPrimeCutJump
import AdS5CFT4.Perturbative.QSCNLONegativeData
import AdS5CFT4.Perturbative.QSCNLOPPhysicalSource

/-! Actual Γ′ upper/lower boundary functions for the strict
negative Laurent data used in the NLO μ correction.
The symmetric part is exactly reciprocal-even; only the
genuinely measured Cauchy half-source contributes to the jump. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Filter
open AdS5CFT4.Perturbative.QSC.GammaPrime
open AdS5CFT4.Perturbative.QSC.SmallSpin (uniformU xy_same_u)
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Curvature (circle rapidity)
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def gammaExterior(g:ℝ)(d:Data)(u:ℂ):ℂ:=gammaPrime g u (negCoeff d.coeff)

def gammaBoundary(g:ℝ)(d:Data)(z:ℂ):ℂ:=
  symGamma g (uniformU g z) (negCoeff d.coeff)-
    z⁻¹*sourceSeries (negCoeff d.coeff) z⁻¹/2

theorem gammaBoundary_upper(g x:ℝ)(G:0<g)(X:|x|<2*g)(d:Data):
    Tendsto (gammaExterior g d) (𝓝[upperSide] (x:ℂ))
      (𝓝 (gammaBoundary g d (upperRoot g x))):=by
  unfold gammaExterior gammaBoundary
  change Tendsto _ _ (𝓝 (symGamma g (rapidity g (upperRoot g x)) (negCoeff d.coeff)-
      (upperRoot g x)⁻¹*sourceSeries (negCoeff d.coeff) (upperRoot g x)⁻¹/2))
  rw [upperRoot_map g x G X,Complex.inv_eq_conj (upperRoot_norm g x G X)]
  exact gammaPrime_upper g x G X _ (negCoeff_abs _ d.absSum)

theorem gammaBoundary_lower(g x:ℝ)(G:0<g)(X:|x|<2*g)(d:Data):
    Tendsto (gammaExterior g d) (𝓝[lowerSide] (x:ℂ))
      (𝓝 (gammaBoundary g d (upperRoot g x)⁻¹)):=by
  unfold gammaExterior gammaBoundary
  rw [xy_same_u,inv_inv]
  change Tendsto _ _ (𝓝 (symGamma g (rapidity g (upperRoot g x)) (negCoeff d.coeff)-
      (upperRoot g x)*sourceSeries (negCoeff d.coeff) (upperRoot g x)/2))
  rw [upperRoot_map g x G X]
  exact gammaPrime_lower g x G X _ (negCoeff_abs _ d.absSum)

theorem gammaBoundary_read(g:ℝ)(d:Data)(D:d.strictNeg)(θ:ℝ):
    gammaBoundary g d (circle θ)=symGamma g (uniformU g (circle θ)) (negCoeff d.coeff)-d.read θ/2:=by
  unfold gammaBoundary
  rw [strictNeg_read_boundary D]

theorem gammaBoundary_diff(g:ℝ)(d:Data)(D:d.strictNeg)(θ:ℝ):
    gammaBoundary g d (circle (-θ))-gammaBoundary g d (circle θ)=
      -(d.read (-θ)-d.read θ)/2:=by
  rw [gammaBoundary_read g d D (-θ),gammaBoundary_read g d D θ,physical_circle_reflect,xy_same_u]
  ring

#print axioms gammaBoundary_upper
#print axioms gammaBoundary_lower
#print axioms gammaBoundary_diff
end AdS5CFT4.Perturbative.QSC.NLOLaurent
