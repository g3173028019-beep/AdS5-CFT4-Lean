import AdS5CFT4.Perturbative.QSCGammaSymHolomorphic
import AdS5CFT4.Perturbative.QSCNLOMuBoundaryRows

/-! The physical Γ′ cut source is smooth in the actual angular
coordinate on both banks, including the two Zhukovsky endpoints.
Use the entire inverse-coordinate source and the independently
holomorphic symmetric contour part. No analytic crossing in
the rapidity variable through its square-root endpoint is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Set Metric
open AdS5CFT4.Perturbative.QSC.GammaPrime
open AdS5CFT4.Perturbative.QSC.SmallSpin (uniformU)
open AdS5CFT4.Perturbative.QSC.Curvature (circle mode mode_norm rapidity)
set_option backward.isDefEq.respectTransparency false

theorem circle_smooth:ContDiff ℝ 2 circle:=by
  unfold circle mode
  apply Complex.contDiff_exp.comp
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

theorem circle_nonzero(θ:ℝ):circle θ≠0:=Complex.exp_ne_zero _
theorem circle_inv_smooth:ContDiff ℝ 2 (fun θ:ℝ=>(circle θ)⁻¹):=
  circle_smooth.inv fun θ=>circle_nonzero θ

theorem uniform_angle_smooth(g:ℝ):ContDiff ℝ 2 (fun θ=>uniformU g (circle θ)):=by
  unfold uniformU
  exact contDiff_const.mul (circle_smooth.add circle_inv_smooth)

theorem uniform_angle_safe(g:ℝ)(θ:ℝ):uniformU g (circle θ)∈safeStrip:=by
  have H:(circle θ)∈sphere (0:ℂ) 1:=by simpa [mem_sphere,dist_zero_right,circle] using mode_norm 1 θ
  change |(rapidity g (circle θ)).im|<1
  rw [circle_rapidity_real g H,abs_zero]
  norm_num

/-- Restrict a genuine complex analytic function along the actual
complex-valued real angular trajectory. -/
theorem analytic_smooth_along(f:ℂ→ℂ)(v:ℝ→ℂ)
    (H:∀θ,AnalyticAt ℂ f (v θ))(V:ContDiff ℝ 2 v):
    ContDiff ℝ 2 (fun θ=>f (v θ)):=by
  rw [contDiff_iff_contDiffAt]
  intro θ
  have A:ContDiffAt ℂ 2 f (v θ):=(H θ).contDiffAt
  have B:ContDiffAt ℝ 2 f (v θ):=A.restrict_scalars ℝ
  exact B.comp θ V.contDiffAt

theorem entire_smooth_along(f:ℂ→ℂ)(v:ℝ→ℂ)
    (H:Differentiable ℂ f)(V:ContDiff ℝ 2 v):
    ContDiff ℝ 2 (fun θ=>f (v θ)):=
  analytic_smooth_along f v (fun θ=>H.analyticAt _) V

theorem gamma_sym_angle_smooth(g:ℝ)(d:Data):
    ContDiff ℝ 2 (fun θ=>symGamma g (uniformU g (circle θ)) (negCoeff d.coeff)):=by
  apply analytic_smooth_along (fun u=>symGamma g u (negCoeff d.coeff)) (fun θ=>uniformU g (circle θ))
  · intro θ
    exact symGamma_analytic g _ (negCoeff_abs _ d.absSum) (uniform_angle_safe g θ)
  · exact uniform_angle_smooth g

theorem gamma_boundary_smooth(g:ℝ)(d:Data)(D:d.strictNeg)(F:ℂ→ℂ)(H:Differentiable ℂ F)
    (R:∀θ:ℝ,d.read θ=F (circle θ)⁻¹):
    ContDiff ℝ 2 (fun θ=>gammaBoundary g d (circle θ)):=by
  have E:(fun θ:ℝ=>gammaBoundary g d (circle θ))=
      (fun θ:ℝ=>symGamma g (uniformU g (circle θ)) (negCoeff d.coeff)-F (circle θ)⁻¹/2):=by
    funext θ
    rw [gammaBoundary_read g d D θ,R θ]
  rw [E]
  exact (gamma_sym_angle_smooth g d).sub ((entire_smooth_along F _ H circle_inv_smooth).div_const 2)

#print axioms gamma_boundary_smooth
end AdS5CFT4.Perturbative.QSC.NLOLaurent
