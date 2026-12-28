import AdS5CFT4.Perturbative.QSCOmegaZeroModeLiouville
import AdS5CFT4.Perturbative.QSCOmegaHolomorphic

/-! Actual source coth/Cauchy field uniformly bounded at both
ends of the exponential cylinder, for every complex direction
rather than only the two real rays. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex MeasureTheory Set Filter Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def endRadius(g:ℝ):ℝ:=cutLo g/2
def endLarge(g:ℝ):ℝ:=2*cutHi g
def sourceField(g:ℝ)(f:ℝ→ℂ)(z:ℂ):ℂ:=
  sourceMoment g f+I/(2*Real.pi)*cauchy g f z

theorem endRadius_pos(g:ℝ):0<endRadius g:=by unfold endRadius cutLo expReal;positivity

theorem end_radius_lt_large(g:ℝ)(G:0<g):endRadius g<endLarge g:=by
  have L:0<cutLo g:=Real.exp_pos _
  have H:cutLo g≤cutHi g:=expReal_strictMono.monotone (by linarith)
  unfold endRadius endLarge
  linarith

theorem end_separated(g:ℝ)(G:0<g)(z:ℂ)(Z:‖z‖<endRadius g∨endLarge g<‖z‖)
    (y:ℝ)(Y:y∈cutSegment g):
    endRadius g≤‖z-(y:ℂ)‖:=by
  have P:0<y:=(Real.exp_pos _).trans_le Y.1
  have U:cutLo g≤cutHi g:=Y.1.trans Y.2
  rcases Z with Z|Z
  · have A:=norm_sub_le (y:ℂ) z
    have K:=norm_le_norm_sub_add (y:ℂ) z
    rw [norm_sub_rev (y:ℂ) z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P] at K
    unfold endRadius at Z ⊢
    linarith [Y.1]
  · have K:=norm_le_norm_sub_add z (y:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos P] at K
    unfold endLarge at Z
    unfold endRadius
    linarith [Y.2,Real.exp_pos (2*Real.pi*(-2*g))]

theorem end_separated_offcut(g:ℝ)(G:0<g)(z:ℂ)(Z:‖z‖<endRadius g∨endLarge g<‖z‖):
    OffCut g z:=by
  intro y Y E
  have H:=end_separated g G z Z y Y
  rw [E,sub_self,norm_zero] at H
  exact (not_le_of_gt (endRadius_pos g)) H

theorem sourceField_end_bounded(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g)):
    ∃M:ℝ,∀z:ℂ,‖z‖<endRadius g∨endLarge g<‖z‖→‖sourceField g f z‖≤M:=by
  obtain ⟨K,B⟩:=isCompact_Icc.exists_bound_of_continuousOn (expDensity_continuous g G f F)
  have K0:0≤K:=(norm_nonneg _).trans (B (cutLo g) ⟨le_rfl,expReal_strictMono.monotone (by linarith)⟩)
  let L:=∫ _ in cutSegment g,K/endRadius g
  refine ⟨‖sourceMoment g f‖+‖I/(2*(Real.pi:ℂ))‖*L,?_⟩
  intro z Z
  have A:‖cauchy g f z‖≤L:=by
    unfold cauchy L
    letI:IsFiniteMeasure (volume.restrict (cutSegment g)):=by unfold cutSegment;infer_instance
    apply norm_integral_le_of_norm_le (integrable_const (K/endRadius g) (μ:=volume.restrict (cutSegment g)))
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=cutSegment g) measurableSet_Icc] with y Y
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (B y Y) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left K0 (endRadius_pos g) (end_separated g G z Z y Y))
  unfold sourceField
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left A (norm_nonneg _))

theorem sourceField_diff(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))(z:ℂ)(Z:OffCut g z):
    DifferentiableAt ℂ (sourceField g f) z:=
  (differentiableAt_const _).add ((cauchy_hasDerivAt g G f F z Z).differentiableAt.const_mul _)

#print axioms end_separated
#print axioms sourceField_end_bounded
end AdS5CFT4.Perturbative.QSC.Omega
