import AdS5CFT4.Moduli.RetardedRadiation
import AdS5CFT4.Localization.PlanarDefect
/-! A comparison, not a claim that an arbitrary accelerated trajectory
preserves SUSY. The independent localized straight/circular defect
susceptibility 2πB and the Lorentzian retarded-string coefficient have
the same leading planar strong-coupling slope. The finite difference
here belongs to that independently protected susceptibility. -/
noncomputable section
namespace AdS5CFT4.Moduli.RetardedString
open Real Filter AdS5CFT4.Localization
open scoped Topology
def response(coupling:ℝ):ℝ:=circleResponse (fun l↦besselRatio (l/4)) coupling
def classicalCoefficient(coupling:ℝ):ℝ:=sqrt coupling/(2*Real.pi)
theorem localization_difference:
    Tendsto (fun l↦2*Real.pi*response l-classicalCoefficient l) atTop (𝓝 (-3/(4*Real.pi))):=by
  have eq(x:ℝ):2*Real.pi*response x-classicalCoefficient x=2*Real.pi*(response x-sqrt x/(4*Real.pi^2)):=by unfold classicalCoefficient;field_simp;ring
  simp_rw [eq]
  convert planar_response_strong.const_mul (2*Real.pi) using 1
  congr 1;field_simp;ring
theorem localization_ratio:
    Tendsto (fun l↦(2*Real.pi*response l-classicalCoefficient l)/sqrt l) atTop (𝓝 0):=by
  exact localization_difference.div_atTop Real.tendsto_sqrt_atTop
theorem independent_power(X:Trajectory)(s:ℝ):
    Tendsto (fun l↦(2*Real.pi*response l*acc2 X s-classicalCoefficient l*acc2 X s)/sqrt l) atTop (𝓝 0):=by
  have h:=localization_ratio.mul_const (acc2 X s)
  simpa only [zero_mul,sub_mul] using h.congr' (.of_forall (fun x↦by ring))
#print axioms localization_difference
#print axioms independent_power
end AdS5CFT4.Moduli.RetardedString
