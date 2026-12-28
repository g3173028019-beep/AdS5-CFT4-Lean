import AdS5CFT4.Perturbative.QSCCurvatureWeakLimit
import AdS5CFT4.Perturbative.TwistTwoContinuedH1

/-! The actual selected QSC curvature's independently measured weak
endpoint and the genuine even-signature continued one-loop gauge
harmonic spin curvature have exactly the same coefficient. This
compares two limits of two different physical source expressions;
integer-spin values alone would not specify the continuation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Filter
open scoped Topology
theorem gauge_zeta_match(n:ℕ):TwistTwo.Z n=BES.zeta n:=rfl

theorem gauge_curvature_weak:
    Tendsto (fun s:ℝ=>((8*((TwistTwo.HC s-s*TwistTwo.Z 2)/s^2):ℝ):ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-8*(BES.zeta 3:ℂ))):=by
  have T:=tendsto_const_nhds.mul TwistTwo.HC_second (a:=(8:ℝ))
  have B:=Complex.continuous_ofReal.continuousAt.tendsto.comp T
  convert B using 1
  · simp only [Function.comp_def]
  · rw [gauge_zeta_match]
    push_cast
    ring

theorem independent_curvature_matching:
    Tendsto (fun g=>curvature g/(g:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (-8*(BES.zeta 3:ℂ))) ∧
    Tendsto (fun s:ℝ=>((8*((TwistTwo.HC s-s*TwistTwo.Z 2)/s^2):ℝ):ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-8*(BES.zeta 3:ℂ))):=
  ⟨actual_QSC_curvature_weak,gauge_curvature_weak⟩

#print axioms independent_curvature_matching
end AdS5CFT4.Perturbative.QSC.Curvature
