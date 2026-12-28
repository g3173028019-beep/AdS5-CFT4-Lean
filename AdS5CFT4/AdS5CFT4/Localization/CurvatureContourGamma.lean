import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.CauchyIntegral
/-! Literal logarithmic derivative of the Gamma ratio in 1510.02098
(3.33), 2203.09556 (A.1). On real u the two Gamma arguments stay in
the positive real half-plane, and the constant kernel at zero is
exactly −2iγ_E. No additive renormalization is presumed. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureContour

lemma gamma_no_pole_pos(z:ℂ)(H:0 < z.re):∀n:ℕ,z≠-(n:ℂ):=by
  intro n E
  have A:=congrArg Complex.re E
  rw [Complex.neg_re,Complex.natCast_re] at A
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma digamma_cont_pos(z:ℂ)(H:0 < z.re):ContinuousAt Complex.digamma z:=by
  let U:Set ℂ:={x|0 < x.re}
  have O:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have D:DifferentiableOn ℂ Complex.Gamma U:=by
    intro x X
    exact (Complex.differentiableAt_Gamma x (gamma_no_pole_pos x X)).differentiableWithinAt
  have A:AnalyticAt ℂ Complex.Gamma z:=D.analyticAt (O.mem_nhds H)
  unfold Complex.digamma logDeriv
  exact A.deriv.continuousAt.div A.continuousAt (Complex.Gamma_ne_zero (gamma_no_pole_pos z H))

def gammaRatio(z:ℂ):ℂ:=Complex.Gamma (1+I*z)/Complex.Gamma (1-I*z)
def gammaKernel(u:ℝ):ℂ:=I*(Complex.digamma (1+I*(u:ℂ))+Complex.digamma (1-I*(u:ℂ)))

lemma plus_re(u:ℝ):(1+I*(u:ℂ)).re=1:=by simp [Complex.mul_re]
lemma minus_re(u:ℝ):(1-I*(u:ℂ)).re=1:=by simp [Complex.mul_re]

theorem actual_logderiv(u:ℝ):logDeriv gammaRatio (u:ℂ)=gammaKernel u:=by
  have P:0 < (1+I*(u:ℂ)).re:=by rw [plus_re];norm_num
  have Q:0 < (1-I*(u:ℂ)).re:=by rw [minus_re];norm_num
  have GP:=Complex.differentiableAt_Gamma _ (gamma_no_pole_pos _ P)
  have GQ:=Complex.differentiableAt_Gamma _ (gamma_no_pole_pos _ Q)
  have A:=Complex.Gamma_ne_zero (gamma_no_pole_pos _ P)
  have B:=Complex.Gamma_ne_zero (gamma_no_pole_pos _ Q)
  have AP:HasDerivAt (fun z:ℂ=>1+I*z) I (u:ℂ):=by
    convert (((hasDerivAt_id' (u:ℂ)).const_mul I).const_add 1) using 1 <;>ring
  have AQ:HasDerivAt (fun z:ℂ=>1-I*z) (-I) (u:ℂ):=by
    convert (((hasDerivAt_id' (u:ℂ)).const_mul I).neg.const_add 1) using 1 <;>ring
  have P0:=GP.hasDerivAt.comp (u:ℂ) AP
  have Q0:=GQ.hasDerivAt.comp (u:ℂ) AQ
  have H0:HasDerivAt gammaRatio
    (((deriv Complex.Gamma (1+I*(u:ℂ))*I)*Complex.Gamma (1-I*(u:ℂ))-
      Complex.Gamma (1+I*(u:ℂ))*(deriv Complex.Gamma (1-I*(u:ℂ))*(-I)))/
    (Complex.Gamma (1-I*(u:ℂ)))^2) (u:ℂ):=P0.div Q0 B
  unfold gammaKernel Complex.digamma
  rw [logDeriv_apply,H0.deriv,logDeriv_apply,logDeriv_apply]
  unfold gammaRatio
  field_simp [A,B]
  ring

theorem gammaKernel_cont:Continuous gammaKernel:=by
  rw [continuous_iff_continuousAt]
  intro u
  have A:=digamma_cont_pos (1+I*(u:ℂ)) (by rw [plus_re];norm_num)
  have B:=digamma_cont_pos (1-I*(u:ℂ)) (by rw [minus_re];norm_num)
  have C:Continuous (fun u:ℝ=>1+I*(u:ℂ)):=by fun_prop
  have D:Continuous (fun u:ℝ=>1-I*(u:ℂ)):=by fun_prop
  have S:=ContinuousAt.comp (f:=fun v:ℝ=>1+I*(v:ℂ)) (g:=Complex.digamma) A (C.continuousAt (x:=u))
  have T:=ContinuousAt.comp (f:=fun v:ℝ=>1-I*(v:ℂ)) (g:=Complex.digamma) B (D.continuousAt (x:=u))
  change ContinuousAt (fun v:ℝ=>Complex.digamma (1+I*(v:ℂ))) u at S
  change ContinuousAt (fun v:ℝ=>Complex.digamma (1-I*(v:ℂ))) u at T
  have W:ContinuousAt (fun v:ℝ=>I*(Complex.digamma (1+I*(v:ℂ))+Complex.digamma (1-I*(v:ℂ)))) u:=
    continuousAt_const.mul (S.add T)
  exact W

theorem gammaKernel_zero:gammaKernel 0= -2*I*(Real.eulerMascheroniConstant:ℂ):=by
  unfold gammaKernel
  rw [Complex.ofReal_zero,mul_zero,add_zero,sub_zero,digamma_one]
  ring

#print axioms actual_logderiv
#print axioms gammaKernel_zero
end AdS5CFT4.Localization.CurvatureContour
