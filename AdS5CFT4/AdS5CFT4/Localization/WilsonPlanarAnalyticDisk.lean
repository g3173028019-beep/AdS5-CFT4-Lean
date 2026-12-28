import AdS5CFT4.Localization.WilsonComplexBesselDerivative
/-! Actual complex analytic planar response in the isolated zero-free disk. -/
noncomputable section
open Complex
namespace AdS5CFT4.Localization.WilsonZeros
theorem planar_response_analytic(z:ℂ)(Z:‖z‖<firstRoot):AnalyticAt ℂ planarResponse z:=by
  unfold planarResponse
  have H:AnalyticAt ℂ (cShift 2) z:=
    (show Differentiable ℂ (cShift 2) from fun w=>(cShift_deriv 2 w).differentiableAt).analyticAt z
  have A:AnalyticAt ℂ (fun w:ℂ=>w/(2*(Real.pi:ℂ)^2)) z:=
    (analyticAt_id : AnalyticAt ℂ (id:ℂ → ℂ) z).div_const
  have B:AnalyticAt ℂ (fun w:ℂ=>cShift 2 w/cBessel w) z:=
    H.div (cBessel_entire z) (planar_inside_nonzero z Z)
  exact A.mul B


#print axioms planar_response_analytic
end AdS5CFT4.Localization.WilsonZeros
