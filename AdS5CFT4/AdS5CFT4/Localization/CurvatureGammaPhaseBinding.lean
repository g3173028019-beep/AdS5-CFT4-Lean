import AdS5CFT4.Localization.CurvatureGammaEuler
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
/-! The actual log-derivative of the Γ quotient is the convergent
Euler phase derivative, including its unique harmonic-log constant.
This fixes the finite part of the literal K0 kernel independently of
either published curvature normalization. -/
noncomputable section
open Complex Real Set Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureGammaPhase
open AdS5CFT4.Localization.CurvatureContour

lemma sum_inv_p(N:ℕ):(∑j∈range N,1/p j)=(harmonic N:ℝ):=by
  induction N with
  | zero=>simp [harmonic]
  | succ N ih=>
    rw [sum_range_succ,ih,harmonic_succ]
    push_cast
    simp [p,one_div]

lemma finite_phase_eq(N:ℕ)(u:ℝ):
    u*Real.log (N:ℝ)-(∑j∈range (N+1),arctan (u/p j))=
    u*(Real.log (N:ℝ)-(harmonic (N+1):ℝ))+(∑j∈range (N+1),term j u):=by
  have E:(∑j∈range (N+1),u/p j)=u*(harmonic (N+1):ℝ):=by
    rw [←sum_inv_p,Finset.mul_sum]
    apply sum_congr rfl
    intro j _;ring
  unfold term
  rw [sum_sub_distrib,E]
  ring
lemma harmonicLog_tendsto:
    Tendsto (fun N:ℕ=>Real.log (N:ℝ)-(harmonic (N+1):ℝ)) atTop (𝓝 (-eulerMascheroniConstant)):=by
  have A:=Real.tendsto_harmonic_sub_log.neg
  have B:Tendsto (fun N:ℕ=>((N:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have E:=A.sub B
  rw [sub_zero] at E
  apply E.congr
  intro N
  rw [harmonic_succ]
  push_cast
  ring
lemma actual_finite_phase_limit(u:ℝ):
    Tendsto (fun N:ℕ=>u*Real.log (N:ℝ)-(∑j∈range (N+1),arctan (u/p j)))
      atTop (𝓝 (phase u)):=by
  have S:=((term_sum u).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have T:=(harmonicLog_tendsto.const_mul u).add S
  unfold phase
  rw [mul_comm (-eulerMascheroniConstant) u]
  apply T.congr
  intro N
  exact (finite_phase_eq N u).symm

theorem actual_gamma_phase(u:ℝ):
    gammaRatio (u:ℂ)=Complex.exp (2*I*(phase u:ℂ)):=by
  have A:0<(1-I*(u:ℂ)).re:=by rw [minus_re];norm_num
  have G:Gamma (1-I*(u:ℂ))≠0:=Gamma_ne_zero (gamma_no_pole_pos _ A)
  have P: Tendsto (fun N:ℕ=>GammaSeq (1+I*(u:ℂ)) N/GammaSeq (1-I*(u:ℂ)) N)
      atTop (𝓝 (gammaRatio (u:ℂ))):=
    (Complex.GammaSeq_tendsto_Gamma (1+I*(u:ℂ))).div (Complex.GammaSeq_tendsto_Gamma (1-I*(u:ℂ))) G
  have Q0:Continuous (fun t:ℝ=>Complex.exp (2*I*(t:ℂ))):=by fun_prop
  have Q:=Q0.continuousAt.tendsto.comp (actual_finite_phase_limit u)
  apply tendsto_nhds_unique P
  apply Q.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N H
  exact (gammaSeq_ratio u N H.ne').symm

theorem actual_gamma_kernel(u:ℝ):
    gammaKernel u=2*I*((-eulerMascheroniConstant+∑'n:ℕ,slope n u:ℝ):ℂ):=by
  have A:0<(1+I*(u:ℂ)).re:=by rw [plus_re];norm_num
  have B:0<(1-I*(u:ℂ)).re:=by rw [minus_re];norm_num
  have P:HasDerivAt (fun z:ℂ=>1+I*z) I (u:ℂ):=by
    convert (((hasDerivAt_id' (u:ℂ)).const_mul I).const_add 1) using 1 <;> ring
  have Q:HasDerivAt (fun z:ℂ=>1-I*z) (-I) (u:ℂ):=by
    convert (((hasDerivAt_id' (u:ℂ)).const_mul I).neg.const_add 1) using 1 <;> ring
  have Gp:=Complex.differentiableAt_Gamma _ (gamma_no_pole_pos _ A)
  have Gm:=Complex.differentiableAt_Gamma _ (gamma_no_pole_pos _ B)
  have G:Gamma (1-I*(u:ℂ))≠0:=Gamma_ne_zero (gamma_no_pole_pos _ B)
  have Rp:DifferentiableAt ℂ (fun z:ℂ=>Complex.Gamma (1+I*z)) (u:ℂ):=
    Gp.comp (u:ℂ) P.differentiableAt
  have Rm:DifferentiableAt ℂ (fun z:ℂ=>Complex.Gamma (1-I*z)) (u:ℂ):=
    Gm.comp (u:ℂ) Q.differentiableAt
  have R:DifferentiableAt ℂ gammaRatio (u:ℂ):=Rp.div Rm G
  have J:=R.hasDerivAt.comp_ofReal
  have H:=(((actual_phase_deriv u).ofReal_comp).const_mul (2*I)).cexp
  have E:(fun t:ℝ=>gammaRatio (t:ℂ))=fun t:ℝ=>Complex.exp (2*I*(phase t:ℂ)):=funext actual_gamma_phase
  rw [E] at J
  have K:=J.unique H
  rw [←actual_logderiv,logDeriv_apply,K,actual_gamma_phase]
  field_simp [Complex.exp_ne_zero]

def regularTerm(n:ℕ)(u:ℝ):ℝ:=1/(p n*(p n^2+u^2))
def regular(u:ℝ):ℝ:=∑'n:ℕ,regularTerm n u
lemma regular_bound(n:ℕ)(u:ℝ):‖regularTerm n u‖≤1/(p n)^3:=by
  have P:=p_pos n
  unfold regularTerm
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left zero_le_one (pow_pos P _)
  nlinarith only [mul_nonneg P.le (sq_nonneg u)]
lemma regular_cont:Continuous regular:=by
  apply continuousOn_univ.mp
  unfold regular
  apply continuousOn_tsum _ p_sum (fun n u _=>regular_bound n u)
  intro n
  unfold regularTerm
  exact (continuous_const.div₀ (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
    (fun u=>mul_ne_zero (p_pos n).ne' (ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos (p_pos n) 2) (sq_nonneg u))))).continuousOn
theorem gammaKernel_exact(u:ℝ):
    gammaKernel u= -2*I*(eulerMascheroniConstant:ℂ)+
      2*I*(u:ℂ)^2*(regular u:ℂ):=by
  rw [actual_gamma_kernel]
  have E:(∑'n:ℕ,slope n u)=u^2*regular u:=by
    unfold regular
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    unfold slope regularTerm
    ring
  rw [E]
  push_cast
  ring
lemma regular_zero:regular 0=∑'n:ℕ,1/(p n)^3:=by
  unfold regular
  apply tsum_congr
  intro n;unfold regularTerm;ring_nf

#print axioms actual_gamma_phase
#print axioms gammaKernel_exact
#print axioms regular_cont
end AdS5CFT4.Localization.CurvatureGammaPhase
