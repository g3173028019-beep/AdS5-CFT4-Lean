import AdS5CFT4.Localization.MassWilsonWeak
import AdS5CFT4.Localization.MassWilsonCenter
/-! # First divided mass curvature is the actual centered pair moment
The source m derivatives are those of the original massive partition;
this is an independently fixed exponential test, not a series at
fixed Cartan coordinate with an unjustified exchanged integral.
-/
noncomputable section
open MeasureTheory Real Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson
open MassKernel MassAction MassPairs MassHessian

theorem weak_covariance{N:ℕ}(N0:0<N)(W:Test N):
    Tendsto (fun s:ℝ↦deriv (deriv (fun m↦log (normalized W s m))) 0 /s^2)
      (𝓝[≠] 0) (𝓝 (6*moment 3*((∫x,W.w x*pair 2 x ∂weylMeasure N)/(∫x,W.w x ∂weylMeasure N)-
        2*N*((N:ℝ)^2-1)))):=by
  have U:=MassPerturbation.leading N0
  simp only [log_mass_hessian] at U
  have T:=((actual_weighted_limit W).div_const (∫x,W.w x ∂weylMeasure N)).sub U
  have A:(fun s:ℝ↦deriv (deriv (fun m↦log (normalized W s m))) 0 /s^2)=
      fun s↦(∫x,W.w x*MassAction.insert s x ∂weylMeasure N)/s^2/(∫x,W.w x ∂weylMeasure N)-response N s/s^2:=by
    funext s
    rw [mixed_log_hessian,sub_div,div_right_comm]
  rw [A]
  convert T using 1
  ring

theorem weak_circle_covariance{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ):
    Tendsto (fun s:ℝ↦circleMixed N0 b s t/s^2) (𝓝[≠] 0)
      (𝓝 (6*moment 3*((∫x,traceCircle b t x*pair 2 x ∂weylMeasure N)/(∫x,traceCircle b t x ∂weylMeasure N)-
        2*N*((N:ℝ)^2-1)))):=weak_covariance N0 (circleTest N0 b t)

#print axioms weak_covariance
#print axioms weak_circle_covariance
end AdS5CFT4.Localization.MassWilson
