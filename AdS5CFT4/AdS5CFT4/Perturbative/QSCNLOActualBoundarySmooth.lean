import AdS5CFT4.Perturbative.QSCNLOGammaAngularSmooth
import AdS5CFT4.Perturbative.QSCSmallSpinMuAnalyticRows

/-! Actual Γ′ boundary values of all five NLO μ coefficients
are twice continuously differentiable in the physical circle
parameter, from the literal polynomial/entire Bessel and contour
functions. No smoothness is postulated for any measured μ data. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC.SmallSpin
  (uniformU speriod besselA besselB yy primU poly13 Arem Brem Crem Drem
    Arem_diff Brem_diff Crem_diff Drem_diff period_diff)
open AdS5CFT4.Perturbative.QSC.Curvature (circle)
set_option backward.isDefEq.respectTransparency false

theorem gamma_wpow_smooth(g:ℝ)(n:ℕ)(N:0<n):
    ContDiff ℝ 2 (fun θ=>gammaBoundary g (wpow n) (circle θ)):=
  gamma_boundary_smooth g _ (wpow_strictNeg N) _ (differentiable_id.pow _) (wpow_read n)

theorem gamma_weighted_boundary_smooth(g:ℝ)(d:Data)(D:d.strictNeg)(F:ℂ→ℂ)
    (H:Differentiable ℂ F)
    (R:∀θ:ℝ,d.read θ=((circle θ)⁻¹)^2*F (circle θ)⁻¹):
    ContDiff ℝ 2 (fun θ=>gammaBoundary g d (circle θ)):=
  gamma_boundary_smooth g d D (fun w=>w^2*F w)
    ((differentiable_id.pow 2).mul H) R

theorem gamma_aData_smooth(g:ℝ)(c:ℝ)(C:0<c):
    ContDiff ℝ 2 (fun θ=>gammaBoundary g (aData c C) (circle θ)):=
  gamma_weighted_boundary_smooth g (aData c C) (aData_strictNeg c C)
    (Arem c) (Arem_diff c C) (aData_read c C)

theorem gamma_bData_smooth(g:ℝ)(c:ℝ)(C:0<c):
    ContDiff ℝ 2 (fun θ=>gammaBoundary g (bData c C) (circle θ)):=
  gamma_weighted_boundary_smooth g (bData c C) (bData_strictNeg c C)
    (Brem c) (Brem_diff c C) (bData_read c C)

theorem gamma_cData_smooth(g:ℝ)(c:ℝ)(C:0<c):
    ContDiff ℝ 2 (fun θ=>gammaBoundary g (cData c C) (circle θ)):=
  gamma_weighted_boundary_smooth g (cData c C) (cData_strictNeg c C)
    (Crem c) (Crem_diff c C) (cData_read c C)

theorem gamma_dData_smooth(g:ℝ)(c:ℝ)(C:0<c):
    ContDiff ℝ 2 (fun θ=>gammaBoundary g (dData c C) (circle θ)):=
  gamma_weighted_boundary_smooth g (dData c C) (dData_strictNeg c C)
    (Drem c) (Drem_diff c C) (dData_read c C)

theorem period_angle_smooth(g:ℝ):ContDiff ℝ 2 (fun θ=>speriod (uniformU g (circle θ))):=
  entire_smooth_along _ _ period_diff (uniform_angle_smooth g)

theorem poly13_angle_smooth(g:ℝ):ContDiff ℝ 2 (fun θ=>poly13 g (uniformU g (circle θ))):=
  entire_smooth_along _ _ (by unfold poly13;fun_prop) (uniform_angle_smooth g)
theorem primU_angle_smooth(g:ℝ):ContDiff ℝ 2 (fun θ=>primU g (uniformU g (circle θ))):=
  entire_smooth_along _ _ (by unfold primU yy;fun_prop) (uniform_angle_smooth g)
theorem yy_angle_smooth(g:ℝ):ContDiff ℝ 2 (fun θ=>yy (uniformU g (circle θ))):=
  entire_smooth_along _ _ (by unfold yy;fun_prop) (uniform_angle_smooth g)

theorem gb12_smooth(g:ℝ)(G:0<g)(ε:ℂ):
    ContDiff ℝ 2 (fun θ=>gb12 g G ε (circle θ)):=by
  unfold gb12
  exact contDiff_const.mul (((contDiff_const.mul (gamma_wpow_smooth g 1 (by decide))).add
    (gamma_aData_smooth g (2*π*g) (by positivity))).sub
      ((period_angle_smooth g).mul (gamma_wpow_smooth g 2 (by decide))))

theorem gb13_smooth(g:ℝ)(ε:ℂ):ContDiff ℝ 2 (fun θ=>gb13 g ε (circle θ)):=by
  unfold gb13
  exact contDiff_const.mul ((poly13_angle_smooth g).sub
    (contDiff_const.mul (gamma_wpow_smooth g 2 (by decide))))

theorem gb14_smooth(g:ℝ)(G:0<g)(ε:ℂ):
    ContDiff ℝ 2 (fun θ=>gb14 g G ε (circle θ)):=by
  unfold gb14
  exact (gb12_smooth g G ε).neg.add (contDiff_const.mul
    (((gamma_bData_smooth g (2*π*g) (by positivity)).add
      (contDiff_const.mul (primU_angle_smooth g))).sub
      ((period_angle_smooth g).mul (yy_angle_smooth g))))

theorem gb24_smooth(g:ℝ)(G:0<g)(ε:ℂ):
    ContDiff ℝ 2 (fun θ=>gb24 g G ε (circle θ)):=by
  unfold gb24
  exact contDiff_const.mul (((contDiff_const.mul (yy_angle_smooth g)).add
    (gamma_cData_smooth g (2*π*g) (by positivity))).add
      ((period_angle_smooth g).mul ((contDiff_const.mul (gamma_wpow_smooth g 1 (by decide))).add
        (gamma_dData_smooth g (2*π*g) (by positivity)))))

theorem gb34_smooth(g:ℝ)(G:0<g)(ε:ℂ):
    ContDiff ℝ 2 (fun θ=>gb34 g G ε (circle θ)):=by
  unfold gb34
  exact (contDiff_const.mul (gb14_smooth g G ε)).add
    ((period_angle_smooth g).mul (gb13_smooth g ε))

#print axioms gb12_smooth
#print axioms gb13_smooth
#print axioms gb14_smooth
#print axioms gb24_smooth
#print axioms gb34_smooth
end AdS5CFT4.Perturbative.QSC.NLOLaurent
