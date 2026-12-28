import AdS5CFT4.Gauge.RNChaosPullback
import AdS5CFT4.Gauge.RNChaosMaxwellShell
import AdS5CFT4.Gauge.ChaosNullShell
/-! Actual charged horizon null-junction screening. The generic
three-transverse-direction null shape theorem was proved from
the original Kruskal embeddings; here its charged chart and
finite Maxwell matching are independent. The Einstein null-shell
distributional junction law is the classical physical input,
with no Maxwell surface current in the selected shift. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChaos
open Real
theorem coef_diff_horizon {e:ℝ}(ep:e<2):DifferentiableAt ℝ (coef e) 1:=by
  have C:DifferentiableAt ℝ (radialFactor e) 1:=by unfold radialFactor;fun_prop (disch := norm_num)
  have W:DifferentiableAt ℝ (smoothWeight e) 1:=by
    unfold smoothWeight
    exact (((true_regular_strict ep (by norm_num:1≤(1:ℝ))).hasDerivAt.const_mul _).exp).differentiableAt
  have K:0<kap e:=sub_pos.mpr ep
  unfold coef
  exact C.neg.div (W.const_mul _) (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ K.ne')) (weight_pos e 1).ne')
theorem actual_null_coef_jet {e:ℝ}(ep:e<2):DifferentiableAt ℝ (nullCoef e ep) 0:=by
  have R:radius e ep 0=1:=radius_horizon ep
  unfold nullCoef
  apply DifferentiableAt.comp (g:=coef e) (f:=radius e ep)
  · rw [R];exact coef_diff_horizon ep
  · exact (radius_jet ep).hasDerivAt.differentiableAt
theorem actual_null_horizon_jump {e:ℝ}(ep:e<2)(V h:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ):
    AdS5CFT4.Gauge.Chaos.Shell.expansion (nullCoef e ep 0) (warp e ep 0)
      (deriv (nullCoef e ep) 0) (deriv (warp e ep) 0) (V+h) g D-
    AdS5CFT4.Gauge.Chaos.Shell.expansion (nullCoef e ep 0) (warp e ep 0)
      (deriv (nullCoef e ep) 0) (deriv (warp e ep) 0) V 0 0=
        (∑i:Fin 3,D i i)-3*kap e*h:=by
  rw [AdS5CFT4.Gauge.Chaos.Shell.jump,charged_screening_chart ep,(horizon_values ep).2.1,div_one]
theorem physical_Maxwell_horizon_match {e:ℝ}(ep:e<2)(Q:ℝ)(g:Fin 3→ℝ):
    let A:=nullCoef e ep 0
    let B:=warp e ep 0
    let C:=electricD Q 1*A
    (∀v w:Vec,v 0=0→w 0=0→(∑i:Idx,∑j:Idx,v i*shellField C g i j*w j)=0) ∧
    ∀j:Idx,sqrt (-(shellMetric A B g).det)*raisedNormal A B C g j=
      sqrt (-(shellMetric A B (0:Fin 3→ℝ)).det)*raisedNormal A B C 0 j:=by
  dsimp
  have K:0<kap e:=sub_pos.mpr ep
  have A:nullCoef e ep 0≠0:=by rw [(horizon_values ep).1];exact div_ne_zero (by norm_num) K.ne'
  exact actual_Maxwell_junction (B:=warp e ep 0) A _ g
def physicalLyapunov(L H a:ℝ):ℝ:=kap (ratio L H a)*H/L^2
def physicalScreen(L H a:ℝ):ℝ:=sqrt (3*kap (ratio L H a))*H/L^2
def butterfly(L H a:ℝ):ℝ:=physicalLyapunov L H a/physicalScreen L H a
theorem independent_temperature_match {L H:ℝ}(lp:0<L)(hp:0<H)(a:ℝ):
    physicalLyapunov L H a=2*Real.pi*AdS5CFT4.Moduli.Charge.Tcharged L H a:=true_temperature lp hp a
theorem butterfly_exact {L H a:ℝ}(lp:0<L)(hp:0<H)(ep:ratio L H a<2):
    (butterfly L H a)^2=(2-ratio L H a)/3:=by
  have K:0<kap (ratio L H a):=sub_pos.mpr ep
  have S:0<sqrt (3*kap (ratio L H a)):=sqrt_pos.mpr (by positivity)
  unfold butterfly physicalLyapunov physicalScreen
  rw [div_pow,div_pow,div_pow,mul_pow,mul_pow,sq_sqrt (by positivity:0≤3*kap (ratio L H a))]
  field_simp [lp.ne',hp.ne',K.ne',S.ne']
  unfold kap
  ring
theorem neutral_butterfly_limit {L H:ℝ}(lp:0<L)(hp:0<H):(butterfly L H 0)^2=2/3:=by
  rw [butterfly_exact lp hp (by simp [ratio])]
  simp [ratio]
theorem charged_butterfly_gap {L H a:ℝ}(lp:0<L)(hp:0<H)(ep:ratio L H a<2):
    0<(butterfly L H a)^2 ∧ (butterfly L H a)^2≤2/3:=by
  rw [butterfly_exact lp hp ep]
  have A:=ratio_nonneg lp hp a
  constructor <;>linarith
#print axioms actual_null_horizon_jump
#print axioms physical_Maxwell_horizon_match
#print axioms butterfly_exact
end AdS5CFT4.Gauge.RNChaos
