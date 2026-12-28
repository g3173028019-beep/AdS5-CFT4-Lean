import AdS5CFT4.Perturbative.IIBCutShellChart
import Mathlib.MeasureTheory.Function.Jacobian

/-! The actual shell constraints disintegrate the radial volume by the
true change-of-variables theorem. Any measurable window in the positive
energy chart is allowed, not just a symbolic delta manipulation.
The exact mass-shell measure is its density on a=b=0 times S⁸ measure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Real Metric Filter
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure sphere8_area)
open scoped ENNReal Topology

theorem shellVars_cont (Q:ℝ):Continuous (shellVars Q):=by unfold shellVars;fun_prop
theorem shellInv_cont (Q:ℝ):Continuous (shellInv Q):=by
  unfold shellInv radSq shellTime
  fun_prop

def window (Q:ℝ)(U:Set (ℝ×ℝ)):Set (ℝ×ℝ):=source Q∩shellVars Q⁻¹' U

theorem window_meas (Q:ℝ){U:Set (ℝ×ℝ)}(hm:MeasurableSet U):MeasurableSet (window Q U):=
  (source_meas Q).inter ((shellVars_cont Q).measurable hm)

theorem window_image {Q:ℝ}(hq:0<Q){U:Set (ℝ×ℝ)}(hu:U⊆target Q):
    shellVars Q '' window Q U=U:=by
  ext c
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  · intro hc
    refine ⟨shellInv Q c,⟨inv_source (hu hc),?_⟩,vars_inv hq (hu hc)⟩
    change shellVars Q (shellInv Q c)∈U
    rwa [vars_inv hq (hu hc)]

theorem true_shell_change {Q:ℝ}(hq:0<Q){U:Set (ℝ×ℝ)}(hm:MeasurableSet U)(hu:U⊆target Q)
    (F:ℝ×ℝ→ℝ≥0∞):
    (∫⁻x in window Q U,ENNReal.ofReal (x.2^8)*F x)=
      ∫⁻c in U,ENNReal.ofReal (shellDensity Q c)*F (shellInv Q c):=by
  have D:∀ x∈window Q U,HasFDerivWithinAt (shellVars Q) (shellDeriv Q x) (window Q U) x:=
    fun x _=>(shell_jet Q x).hasFDerivWithinAt
  have J:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume:Measure (ℝ×ℝ))
    (window_meas Q hm) D ((shell_inj hq).mono inter_subset_left)
    (fun c=>ENNReal.ofReal (shellDensity Q c)*F (shellInv Q c))
  rw [window_image hq hu] at J
  rw [J]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (window_meas Q hm)] with x hx
  rw [←mul_assoc,←ENNReal.ofReal_mul (abs_nonneg _),density_pull hq hx.1,inv_vars hq hx.1]

theorem density_cont (Q:ℝ):Continuous (shellDensity Q):=by
  unfold shellDensity
  exact ((continuous_snd.comp (shellInv_cont Q)).pow 7).div_const _

theorem target_open (Q:ℝ):IsOpen (target Q):=by
  have t:Continuous (shellTime Q):=by unfold shellTime;fun_prop
  have r:Continuous (radSq Q):=by unfold radSq;fun_prop
  unfold target
  exact (isOpen_lt (continuous_const (y:=(0:ℝ))) t).inter ((isOpen_lt t (continuous_const (y:=Q))).inter (isOpen_lt (continuous_const (y:=(0:ℝ))) r))

/-- The shell density is a continuous honest function at its sampling
point, within an open chart. No distribution at a degenerate root. -/
theorem shell_near_zero {Q:ℝ}(hq:0<Q)(ε:ℝ)(he:0<ε):
    ∃δ>0,ball (0:ℝ×ℝ) δ⊆target Q ∧ ∀ c∈ball (0:ℝ×ℝ) δ,
      |shellDensity Q c-(Q/2)^6/8|<ε:=by
  obtain ⟨a,ha,hsub⟩:=Metric.isOpen_iff.mp (target_open Q) 0 (zero_target hq)
  obtain ⟨b,hb,h⟩:=Metric.continuousAt_iff.mp (density_cont Q).continuousAt ε he
  refine ⟨min a b,lt_min ha hb,(ball_subset_ball (min_le_left _ _)).trans hsub,?_⟩
  intro c hc
  rw [←density_center hq,←Real.dist_eq]
  exact h (lt_of_lt_of_le hc (min_le_right _ _))

def phaseMeasure (Q:ℝ):Measure P10 :=
  ENNReal.ofReal (shellDensity Q 0) • Measure.map (momentum Q) sphere8Measure

theorem momentum_cont (Q:ℝ):Continuous (momentum Q):=by unfold momentum;fun_prop

theorem phase_read (Q:ℝ){F:P10→ℝ≥0∞}(fm:Measurable F):
    (∫⁻p,F p ∂phaseMeasure Q)=ENNReal.ofReal (shellDensity Q 0)*
      ∫⁻ω,F (momentum Q ω) ∂sphere8Measure:=by
  rw [phaseMeasure,lintegral_smul_measure,lintegral_map fm (momentum_cont Q).measurable]
  rfl

theorem phase_mass {Q:ℝ}(hq:0<Q):
    (phaseMeasure Q).real univ=π^4*Q^6/1680:=by
  unfold Measure.real phaseMeasure
  rw [smul_apply,Measure.map_apply (momentum_cont Q).measurable MeasurableSet.univ,preimage_univ,smul_eq_mul,
      ENNReal.toReal_mul,density_center hq,ENNReal.toReal_ofReal (by positivity),
      ←Measure.real,sphere8_area]
  ring

theorem phase_positive {Q:ℝ}(hq:0<Q):0<(phaseMeasure Q).real univ:=by
  rw [phase_mass hq];positivity

#print axioms true_shell_change
#print axioms shell_near_zero
#print axioms phase_read
#print axioms phase_mass
end AdS5CFT4.Perturbative.IIBCut
