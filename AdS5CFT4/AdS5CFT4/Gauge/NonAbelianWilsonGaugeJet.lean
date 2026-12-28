import AdS5CFT4.Gauge.NonAbelianWilsonVectorJet

/-! Identify the real infinitesimal variation of the very same
finite matrix gauge family used for the dressed-vector Ward with
the canonical generator dΛ+[Λ,B]. The true mixed first parameter
and radial derivative of exp(εΛ(s)) is obtained from the analytic
matrix exponential, not from replacing a noncommuting derivative by
exp(εΛ)Λ′ at arbitrary ε. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Matrix NormedSpace
open scoped Matrix.Norms.Operator Topology

theorem actual_radial_exp_derivative {Λ:ℝ→M}(CΛ:ContDiff ℝ 1 Λ)(ε s:ℝ):
    expGaugeD Λ ε s=fderiv ℝ (exp:M→M) (ε • Λ s) (ε • deriv Λ s):=by
  have E:ContDiff ℝ 1 (exp:M→M):=AnalyticOnNhd.contDiff (fun x _=>NormedSpace.exp_analytic (𝕂:=ℝ) x)
  have D:=((E.differentiable (by norm_num) (ε • Λ s)).hasFDerivAt.comp_hasDerivAt s
    (((CΛ.differentiable (by norm_num) s).hasDerivAt).const_smul ε))
  exact D.deriv

private theorem generic_mixed_radial_jet {A:Type*}[NormedRing A][NormedAlgebra ℝ A][CompleteSpace A]
    {Λ:ℝ→A}(CΛ:ContDiff ℝ 1 Λ)(s:ℝ):
    HasDerivAt (fun ε:ℝ=>deriv (fun t:ℝ=>exp (ε • Λ t)) s) (deriv Λ s) 0:=by
  have E:ContDiff ℝ 2 (exp:A→A):=AnalyticOnNhd.contDiff (fun x _=>NormedSpace.exp_analytic (𝕂:=ℝ) x)
  have D:ContDiff ℝ 1 (fderiv ℝ (exp:A→A)):=E.fderiv_right (by norm_num)
  have C:ContDiff ℝ 1 (fun ε:ℝ=>fderiv ℝ (exp:A→A) (ε • Λ s)):=
    D.comp (contDiff_id.smul contDiff_const)
  have H:HasDerivAt (fun ε:ℝ=>fderiv ℝ (exp:A→A) (ε • Λ s))
      (deriv (fun ε:ℝ=>fderiv ℝ (exp:A→A) (ε • Λ s)) 0) 0:=
    (C.differentiable (by norm_num) 0).hasDerivAt
  have K:=H.clm_apply ((hasDerivAt_id' (0:ℝ)).smul_const (deriv Λ s))
  have F:fderiv ℝ (exp:A→A) (0:A)=1:=(hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=A)).fderiv
  have Q (ε:ℝ):deriv (fun t:ℝ=>exp (ε • Λ t)) s=fderiv ℝ (exp:A→A) (ε • Λ s) (ε • deriv Λ s):=by
    have X:HasFDerivAt (exp:A→A) (fderiv ℝ (exp:A→A) (ε • Λ s)) (ε • Λ s):=
      (E.differentiable (by norm_num) (ε • Λ s)).hasFDerivAt
    have T:HasDerivAt (fun t:ℝ=>ε • Λ t) (ε • deriv Λ s) s:=
      ((CΛ.differentiable (by norm_num) s).hasDerivAt).const_smul ε
    exact (X.comp_hasDerivAt s T).deriv
  simp_rw [Q]
  apply K.congr_deriv
  simp [F]

theorem actual_mixed_radial_jet {Λ:ℝ→M}(CΛ:ContDiff ℝ 1 Λ)(s:ℝ):
    HasDerivAt (fun ε:ℝ=>expGaugeD Λ ε s) (deriv Λ s) 0:=
  generic_mixed_radial_jet CΛ s

theorem actual_gauge_generator_jet {Λ:ℝ→M}(CΛ:ContDiff ℝ 1 Λ)(B:ℝ→M)(s:ℝ):
    HasDerivAt (fun ε:ℝ=>transform B (expGauge Λ ε) (expGaugeInv Λ ε) (expGaugeD Λ ε) s)
      (deriv Λ s+bracket (Λ s) (B s)) 0:=by
  have G:HasDerivAt (fun ε:ℝ=>expGauge Λ ε s) (Λ s) 0:=by
    have J:=hasDerivAt_exp_smul_const' (Λ s) (0:ℝ)
    rw [zero_smul,exp_zero,mul_one] at J
    exact J
  have I:HasDerivAt (fun ε:ℝ=>expGaugeInv Λ ε s) (-Λ s) 0:=by
    have J:=hasDerivAt_exp_smul_const' (-Λ s) (0:ℝ)
    rw [zero_smul,exp_zero,mul_one] at J
    have E:(fun ε:ℝ=>expGaugeInv Λ ε s)=(fun ε:ℝ=>exp (ε • (-Λ s))):=by funext ε; simp [expGaugeInv,neg_smul,smul_neg]
    rw [E]
    exact J
  have D:=actual_mixed_radial_jet CΛ s
  unfold transform
  apply ((D.fun_mul I).fun_add ((G.mul_const (B s)).fun_mul I)).congr_deriv
  have Z:expGaugeD Λ 0 s=0:=by rw [actual_radial_exp_derivative CΛ,zero_smul,zero_smul,map_zero]
  rw [Z]
  simp [expGauge,expGaugeInv,bracket]
  noncomm_ring

#print axioms actual_radial_exp_derivative
#print axioms actual_mixed_radial_jet
#print axioms actual_gauge_generator_jet
end AdS5CFT4.Gauge.NonAbelianWilson
