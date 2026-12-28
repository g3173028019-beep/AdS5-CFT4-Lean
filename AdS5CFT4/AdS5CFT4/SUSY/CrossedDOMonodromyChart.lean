import AdS5CFT4.SUSY.LorentzInversionMonodromy
import AdS5CFT4.SUSY.LightconeRealSeedRatio
import Mathlib.Analysis.Analytic.ChangeOrigin
/-! Actual crossed four-dimensional ordinary Dolan--Osborn block
continuation around bar z=1. The crossed coordinate w=1−bar z traces
the radius-r circle inside the convergence disk. Both Gauss sums are
single-valued there; only their explicit powers and the external
weight use the true lifted log chart. The radius r<a=1−z keeps the
antisymmetric rational prefactor away from any coincident pole. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Filter Set Blocks MarginalSpin LocalCircleLog
open scoped Topology ENNReal

def seedChart(h r t:ℝ)(z:ℂ):ℂ:=
  Complex.exp ((h:ℂ)*localLog r t z)*(gauss (h:ℂ) h (2*h)).sum (1-z)
def seedPath(h r t:ℝ):ℂ:=
  Complex.exp ((h:ℂ)*lift r t)*(gauss (h:ℂ) h (2*h)).sum (1-path r t)

lemma actual_circle_radius{r:ℝ}(P:0<r)(t:ℝ):‖1-path r t‖=r:=by
  unfold path
  rw [sub_sub_cancel,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P]

lemma actual_circle_sep{a r:ℝ}(P:0<r)(A:r<a)(t:ℝ):(a:ℂ)≠1-path r t:=by
  intro H
  have E:=actual_circle_radius P t
  rw [←H,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P.trans A)] at E
  linarith

theorem actual_seed_chart_analytic(h r t:ℝ)(H:0<h)(P:0<r)(R:r<1):
    AnalyticAt ℂ (seedChart h r t) (path r t):=by
  have B:‖1-path r t‖<1:=by rw [actual_circle_radius P t];exact R
  have A:‖1-path r t‖ₑ<1:=ENNReal.coe_lt_coe.mpr B
  have J:=((gauss (h:ℂ) h (2*h)).analyticOnNhd (1-path r t) (by
      rw [Metric.mem_eball,edist_zero_right]
      exact A.trans_le (gauss_radius _ _ _ (regular_h H))))
  have K:AnalyticAt ℂ (fun z:ℂ=>(gauss (h:ℂ) h (2*h)).sum (1-z)) (path r t):=
    J.comp (analyticAt_const.sub analyticAt_id)
  unfold seedChart
  exact ((analyticAt_const.mul (chart_an P R t)).cexp').mul K

theorem actual_seed_chart_matches(h r t u:ℝ)(P:0<r)(T:|u-t|<π):
    seedChart h r t (path r u)=seedPath h r u:=by
  unfold seedChart seedPath
  rw [chart_path P t u T]

theorem actual_seed_chart_initial(h r:ℝ)(P:0<r)(R:r<1):
    seedChart h r 0=ᶠ[𝓝 (path r 0)](fun z=>seed 0 0 (h:ℂ) (1-z)):=by
  filter_upwards [LorentzInversion.initial_log P R,eventually_ne_nhds (avoids P R 0).2] with z hz hne
  unfold seedChart seed
  rw [hz,add_zero,Complex.cpow_def_of_ne_zero (sub_ne_zero.mpr hne.symm)]
  ring_nf

def crossedChart(δ g h a r t:ℝ)(z:ℂ):ℂ:=
  LorentzInversion.basePower δ a*LorentzInversion.powerChart δ r t z*
    pref (a:ℂ) (1-z)*
    (seed 0 0 (g:ℂ) (a:ℂ)*seedChart h r t z-seed 0 0 (h:ℂ) (a:ℂ)*seedChart g r t z)

def crossedWave(δ g h a r t:ℝ):ℂ:=
  LorentzInversion.basePower δ a*LorentzInversion.crossedPower δ r t*
    pref (a:ℂ) (1-path r t)*
    (seed 0 0 (g:ℂ) (a:ℂ)*seedPath h r t-seed 0 0 (h:ℂ) (a:ℂ)*seedPath g r t)

theorem actual_crossed_chart_analytic(δ g h a r t:ℝ)(G:0<g)(H:0<h)(P:0<r)(A:r<a)(B:a<1):
    AnalyticAt ℂ (crossedChart δ g h a r t) (path r t):=by
  have R:r<1:=A.trans B
  have N:(a:ℂ)-(1-path r t)≠0:=sub_ne_zero.mpr (actual_circle_sep P A t)
  have K:AnalyticAt ℂ (fun z:ℂ=>pref (a:ℂ) (1-z)) (path r t):=by
    unfold pref
    fun_prop (disch:=exact N)
  have U:=actual_seed_chart_analytic h r t H P R
  have V:=actual_seed_chart_analytic g r t G P R
  unfold crossedChart
  exact ((analyticAt_const.mul (LorentzInversion.power_chart_analytic P R δ t)).mul K).mul
    ((analyticAt_const.mul U).sub (analyticAt_const.mul V))

theorem actual_crossed_chart_matches(δ g h a r t u:ℝ)(P:0<r)(T:|u-t|<π):
    crossedChart δ g h a r t (path r u)=crossedWave δ g h a r u:=by
  unfold crossedChart crossedWave
  rw [LorentzInversion.power_chart_matches P δ t u T,actual_seed_chart_matches h r t u P T,
    actual_seed_chart_matches g r t u P T]

theorem actual_crossed_chart_initial(δ g h a r:ℝ)(P:0<r)(R:r<1):
    crossedChart δ g h a r 0=ᶠ[𝓝 (path r 0)](fun z=>
      LorentzInversion.basePower δ a*Complex.exp ((δ:ℂ)*(Complex.log z-Complex.log (1-z)))*
      block (seed 0 0 (g:ℂ)) (seed 0 0 (h:ℂ)) (a:ℂ) (1-z)):=by
  filter_upwards [LorentzInversion.actual_power_initial P R δ,
    actual_seed_chart_initial h r P R,actual_seed_chart_initial g r P R] with z hz hh hg
  unfold crossedChart block alternating
  rw [hz,hh,hg]
  ring

#print axioms actual_seed_chart_analytic
#print axioms actual_seed_chart_initial
#print axioms actual_crossed_chart_analytic
#print axioms actual_crossed_chart_matches
#print axioms actual_crossed_chart_initial
end AdS5CFT4.SUSY.CrossedDO
