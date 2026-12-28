import AdS5CFT4.Gauge.RindlerQuasinormal
import AdS5CFT4.Gauge.RindlerTortoise
/-! The terminating modes are genuinely ingoing. Transform the
original static e^{-iωt} mode with v=t+r*, r*′=1/f. The horizon
complex power x^{-iΩ/2} cancels exactly. A regular positive-log
expression remains, with nonzero limiting amplitude from P(0)=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set Filter Polynomial
open scoped Topology Polynomial
def regularEF(L:ℝ)(n:ℕ)(Δ ν r:ℝ):ℂ:=
  Complex.exp (I*qOmega n Δ ν*(Real.log (r/(r+L)):ℂ)+(Δ:ℂ)*(Real.log (L/r):ℂ))*
    (qP n Δ ν).eval (compact L r:ℂ)
theorem exact_ingoing_profile {L r:ℝ}(lp:0<L)(rp:L<r)(n:ℕ)(Δ ν:ℝ):
    Complex.exp (I*(qOmega n Δ ν/(L:ℂ))*(tortoise L r:ℂ))*(qRadial L lp n Δ ν).R r=
      regularEF L n Δ ν r:=by
  unfold qRadial liftMode qCompact factoredMode factored powerFactor
  simp only
  rw [←mul_assoc,←Complex.exp_add]
  unfold regularEF qA qB tortoise
  have hp:0<r+L:=by linarith
  rw [log_compact lp rp,complementary_log lp rp,Real.log_div (lp.trans rp).ne' hp.ne']
  push_cast
  congr 2
  field_simp [Complex.ofReal_ne_zero.mpr lp.ne']
  ring
theorem horizon_value {L:ℝ}(lp:0<L)(n:ℕ)(Δ ν:ℝ):
    regularEF L n Δ ν L=Complex.exp (I*qOmega n Δ ν*(Real.log (1/2):ℂ)):=by
  have R:L/(L+L)=1/2:=by field_simp [lp.ne'];norm_num
  have X:compact L L=0:=by unfold compact;field_simp [lp.ne'] <;>ring
  rw [regularEF,R,div_self lp.ne',Real.log_one,Complex.ofReal_zero,mul_zero,add_zero,X,Complex.ofReal_zero]
  unfold qP
  rw [gauss_poly_value_zero,mul_one]
theorem regular_at_horizon {L:ℝ}(lp:0<L)(n:ℕ)(Δ ν:ℝ):DifferentiableAt ℝ (regularEF L n Δ ν) L:=by
  have hp:0<L+L:=add_pos lp lp
  have K:DifferentiableAt ℝ (fun r:ℝ=>r/(r+L)) L:=
    differentiableAt_id.div (differentiableAt_id.add_const L) hp.ne'
  have K':DifferentiableAt ℝ (fun r:ℝ=>L/r) L:=(differentiableAt_const _).div differentiableAt_id lp.ne'
  have L1:DifferentiableAt ℝ (fun r:ℝ=>Real.log (r/(r+L))) L:=by
    change DifferentiableAt ℝ (Real.log ∘ fun r:ℝ=>r/(r+L)) L
    exact (Real.differentiableAt_log (div_ne_zero lp.ne' hp.ne')).comp L K
  have L2:DifferentiableAt ℝ (fun r:ℝ=>Real.log (L/r)) L:=by
    change DifferentiableAt ℝ (Real.log ∘ fun r:ℝ=>L/r) L
    exact (Real.differentiableAt_log (div_ne_zero lp.ne' lp.ne')).comp L K'
  have C:=((L1.hasDerivAt.ofReal_comp).const_mul (I*qOmega n Δ ν)).fun_add
    ((L2.hasDerivAt.ofReal_comp).const_mul (Δ:ℂ))
  have P:=((poly_eval_jet (qP n Δ ν) (compact L L)).scomp L (compact_jet L lp)).differentiableAt
  exact C.cexp.differentiableAt.mul P
theorem genuine_ingoing {L:ℝ}(lp:0<L)(n:ℕ)(Δ ν:ℝ):
    Tendsto (fun r=>Complex.exp (I*(qOmega n Δ ν/(L:ℂ))*(tortoise L r:ℂ))*(qRadial L lp n Δ ν).R r)
      (𝓝[>] L) (𝓝 (regularEF L n Δ ν L)) ∧ regularEF L n Δ ν L≠0 ∧
      DifferentiableAt ℝ (regularEF L n Δ ν) L:=by
  have H:=regular_at_horizon lp n Δ ν
  refine ⟨?_,?_,H⟩
  · apply (H.continuousAt.continuousWithinAt (s:=Ioi L)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (exact_ingoing_profile lp hr n Δ ν).symm
  · rw [horizon_value lp]
    exact Complex.exp_ne_zero _
#print axioms exact_ingoing_profile
#print axioms genuine_ingoing
end AdS5CFT4.Gauge.Rindler
