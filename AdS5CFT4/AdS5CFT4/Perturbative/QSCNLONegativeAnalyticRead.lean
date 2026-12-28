import AdS5CFT4.Perturbative.QSCNLOMuNegativeSources
import AdS5CFT4.Perturbative.QSCShortCutSourceInverse

/-! Actual negative Laurent circle data determine their holomorphic
inverse-coordinate values throughout the disk. The measured
Bessel remainder reads thus extend to the original exterior-root
domain by the actual Cauchy theorem, not an assumed power-series
continuation outside the measured circle. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Metric Set
open AdS5CFT4.Perturbative.QSC.SmallSpin
  (Arem Brem Crem Drem tailRegular_entire besselA regB)
open AdS5CFT4.Perturbative.QSC.ShortCut (sourceSeries source_series_holomorphic source_series_continuous)
open AdS5CFT4.Perturbative.QSC.Curvature (circle mode)
set_option backward.isDefEq.respectTransparency false

def negEval(d:Data)(w:ℂ):ℂ:=w*sourceSeries (negCoeff d.coeff) w

theorem negEval_disk(d:Data):DiffContOnCl ℂ (negEval d) (ball 0 1):=by
  constructor
  · unfold negEval
    exact differentiableOn_id.mul (source_series_holomorphic _ (negCoeff_abs _ d.absSum))
  · rw [closure_ball _ (by norm_num:(1:ℝ)≠0)]
    unfold negEval
    exact continuousOn_id.mul (source_series_continuous _ (negCoeff_abs _ d.absSum))

theorem circle_surjective_unit{w:ℂ}(W:‖w‖=1):∃θ:ℝ,circle θ=w:=by
  refine ⟨w.arg,?_⟩
  have E:=Complex.norm_mul_exp_arg_mul_I w
  rw [W,Complex.ofReal_one,one_mul] at E
  unfold circle mode
  simpa using E

theorem negEval_matches_entire(d:Data)(D:d.strictNeg)(F:ℂ→ℂ)(H:Differentiable ℂ F)
    (B:∀θ:ℝ,d.read θ=F (circle θ)⁻¹){w:ℂ}(W:‖w‖<1):
    negEval d w=F w:=by
  have WB:w∈ball (0:ℂ) 1:=by simpa [mem_ball,dist_zero_right] using W
  have A:DiffContOnCl ℂ F (ball 0 1):=⟨H.differentiableOn,H.continuous.continuousOn⟩
  have J: (∮ v in C(0,1),(v-w)⁻¹ • negEval d v)= (2*Real.pi*I:ℂ) • negEval d w:=
    (negEval_disk d).circleIntegral_sub_inv_smul WB
  have K: (∮ v in C(0,1),(v-w)⁻¹ • F v)= (2*Real.pi*I:ℂ) • F w:=
    A.circleIntegral_sub_inv_smul WB
  have L:(∮ v in C(0,1),(v-w)⁻¹ • negEval d v)=(∮ v in C(0,1),(v-w)⁻¹ • F v):=by
    apply circleIntegral.integral_congr zero_le_one
    intro v V
    have Vn:‖v‖=1:=by simpa [mem_sphere,dist_zero_right] using V
    have Vin:‖v⁻¹‖=1:=by rw [norm_inv,Vn,inv_one]
    obtain ⟨θ,E⟩:=circle_surjective_unit Vin
    have Q:(circle θ)⁻¹=v:=by rw [E,inv_inv]
    have R:=strictNeg_read_boundary D θ
    rw [B θ,Q] at R
    unfold negEval
    dsimp only
    rw [←R]
  rw [J,K,smul_eq_mul,smul_eq_mul] at L
  exact (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) L)

theorem wpow_eval{n:ℕ}(N:0<n){w:ℂ}(W:‖w‖<1):negEval (wpow n) w=w^n:=
  negEval_matches_entire _ (wpow_strictNeg N) _ (differentiable_id.pow _) (wpow_read n) W

theorem regB_diff(c:ℝ)(C:0<c):Differentiable ℂ (regB c):=
  (differentiable_const _).add ((differentiable_id.pow 2).mul (tailRegular_entire c 1 C))

theorem Arem_diff(c:ℝ)(C:0<c):Differentiable ℂ (Arem c):=
  differentiable_id.mul ((tailRegular_entire c 2 C).add (regB_diff c C))

theorem Brem_diff(c:ℝ)(C:0<c):Differentiable ℂ (Brem c):=
  ((differentiable_const _).mul differentiable_id).mul (tailRegular_entire c 1 C)

theorem Crem_diff(c:ℝ)(C:0<c):Differentiable ℂ (Crem c):=
  ((differentiable_id.pow 2).mul (((regB_diff c C).pow 2).sub
    ((tailRegular_entire c 1 C).pow 2))).add ((differentiable_const _).mul (regB_diff c C))

theorem Drem_diff(c:ℝ)(C:0<c):Differentiable ℂ (Drem c):=
  differentiable_id.mul ((tailRegular_entire c 2 C).sub (regB_diff c C))

theorem negEval_weighted(d:Data)(D:d.strictNeg)(F:ℂ→ℂ)(H:Differentiable ℂ F)
    (B:∀θ:ℝ,d.read θ=((circle θ)⁻¹)^2*F (circle θ)⁻¹){w:ℂ}(W:‖w‖<1):
    negEval d w=w^2*F w:=
  negEval_matches_entire d D (fun v=>v^2*F v) ((differentiable_id.pow 2).mul H) B W

theorem aData_eval(c:ℝ)(C:0<c){w:ℂ}(W:‖w‖<1):
    negEval (aData c C) w=w^2*Arem c w:=
  negEval_weighted (aData c C) (aData_strictNeg c C) (Arem c)
    (Arem_diff c C) (aData_read c C) W

theorem bData_eval(c:ℝ)(C:0<c){w:ℂ}(W:‖w‖<1):
    negEval (bData c C) w=w^2*Brem c w:=
  negEval_weighted (bData c C) (bData_strictNeg c C) (Brem c)
    (Brem_diff c C) (bData_read c C) W

theorem cData_eval(c:ℝ)(C:0<c){w:ℂ}(W:‖w‖<1):
    negEval (cData c C) w=w^2*Crem c w:=
  negEval_weighted (cData c C) (cData_strictNeg c C) (Crem c)
    (Crem_diff c C) (cData_read c C) W

theorem dData_eval(c:ℝ)(C:0<c){w:ℂ}(W:‖w‖<1):
    negEval (dData c C) w=w^2*Drem c w:=
  negEval_weighted (dData c C) (dData_strictNeg c C) (Drem c)
    (Drem_diff c C) (dData_read c C) W

#print axioms negEval_matches_entire
#print axioms aData_eval
end AdS5CFT4.Perturbative.QSC.NLOLaurent
