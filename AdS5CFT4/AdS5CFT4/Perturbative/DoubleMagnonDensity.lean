import AdS5CFT4.Perturbative.DoubleMagnonJets

/-! Dimensionless spatial stretch in the head-on worldsheet coordinates. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real
def scaledDensity (v T U : ℝ) :=(2*v*sinh (v*T)*cosh U/D v (cosh U) (sinh (v*T)))^2
end AdS5CFT4.Perturbative.GiantMagnon.Double
