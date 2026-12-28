import AdS5CFT4.SUSY.ComplexSpinEndpointAtom
/-! Actual integrable inversion seed continuation in the complex
exchanged half-weight h, Re h>0. Integrated literal Gauss terms provide
normal convergence with a uniformly summable logarithmic majorant;
the resulting holomorphic function is the original endpoint integral,
not an independently assigned continuation. -/
noncomputable section
namespace AdS5CFT4.SUSY.ComplexSpin
open Real Complex Set Filter MeasureTheory Blocks MarginalSpin PositiveLightcone CrossedDO
open scoped Topology Classical

def integratedCell(c:ℝ)(w:ℝ→ℝ)(n:ℕ)(h:ℂ):ℂ:=
  complexCoeff h n*refExpIntegral c w n h

def inversionCell(w:ℝ→ℝ)(n:ℕ)(h:ℂ)(r:ℝ):ℂ:=
  complexCoeff h n*refExp w n h r

def complexEndpointInversion(c:ℝ)(w:ℝ→ℝ)(h:ℂ):ℂ:=
  ∫r,(w r:ℂ)*seed 0 0 h ((1-r:ℝ):ℂ) ∂endpointMeasure c

lemma actual_integrated_cell_read(c:ℝ)(w:ℝ→ℝ)(n:ℕ)(h:ℂ):
    integratedCell c w n h=∫r,inversionCell w n h r ∂endpointMeasure c:=by
  unfold integratedCell refExpIntegral inversionCell
  rw [integral_const_mul]

lemma actual_inversion_cell_bound{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)
    (h:ℂ)(H:0<h.re)(M:ℝ)(M1:1≤M)(B:‖h‖≤M)(n:ℕ):
    ∀ᵐ r ∂endpointMeasure c,‖inversionCell w n h r‖≤complexLogBound M*refCell w n r:=by
  filter_upwards [actual_refExp_norm_bound Q n h H,ae_restrict_mem measurableSet_Ioo,Q.positive] with r hp hr P
  have Z:0≤1-r:=by linarith [hr.2,Q.range.2]
  have A:0≤refPower w n r:=mul_nonneg P (pow_nonneg Z _)
  unfold inversionCell refCell
  rw [norm_mul]
  calc
    _≤(complexLogBound M/((n:ℝ)+1))*refPower w n r:=
      mul_le_mul (actual_complex_coeff_bound h H M M1 B n) hp (norm_nonneg _) (by positivity [(actual_complexLogBound_pos M M1).le])
    _=_:=by ring

lemma actual_inversion_cell_integrable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(h:ℂ)(H:0<h.re)(n:ℕ):
    Integrable (inversionCell w n h) (endpointMeasure c):=
  (actual_refExp_integrable Q n h H).const_mul _

theorem actual_integrated_cell_bound{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)
    (h:ℂ)(H:0<h.re)(M:ℝ)(M1:1≤M)(B:‖h‖≤M)(n:ℕ):
    (∫r,‖inversionCell w n h r‖ ∂endpointMeasure c)≤complexLogBound M*refMoment c w n:=by
  unfold refMoment
  rw [←integral_const_mul]
  exact integral_mono_ae (actual_inversion_cell_integrable Q h H n).norm
    ((actual_reference_cell_integrable Q n).const_mul _) (actual_inversion_cell_bound Q h H M M1 B n)

lemma actual_inversion_cell_sum{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(h:ℂ)(H:0<h.re):
    ∀ᵐ r ∂endpointMeasure c,HasSum (fun n=>inversionCell w n h r) ((w r:ℂ)*seed 0 0 h ((1-r:ℝ):ℂ)):=by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
  have N:((1-r:ℝ):ℂ)≠0:=by exact_mod_cast Z.1.ne'
  have E:HasSum (fun n:ℕ=>(w r:ℂ)*complexCell h (1-r) n) ((w r:ℂ)*seed 0 0 h ((1-r:ℝ):ℂ)):=
    (actual_complex_seed_sum h H (1-r) Z).mul_left _
  apply E.congr
  intro n
  unfold inversionCell complexCell refExp refPower
  rw [Complex.cpow_def_of_ne_zero N,←Complex.ofReal_log Z.1.le]
  push_cast
  ring

theorem actual_complex_endpoint_inversion_sum{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(h:ℂ)(H:0<h.re):
    Integrable (fun r=>(w r:ℂ)*seed 0 0 h ((1-r:ℝ):ℂ)) (endpointMeasure c) ∧
    complexEndpointInversion c w h=∑'n,integratedCell c w n h:=by
  let M:=‖h‖+1
  have M1:1≤M:=by dsimp [M];linarith [norm_nonneg h]
  have B:‖h‖≤M:=by dsimp [M];linarith
  have I:=actual_inversion_cell_sum Q h H
  have S:Summable (fun n=>∫r,‖inversionCell w n h r‖ ∂endpointMeasure c):=
    ((actual_reference_moment_summable Q).mul_left (complexLogBound M)).of_nonneg_of_le
      (fun _=>integral_nonneg (fun _=>norm_nonneg _)) (actual_integrated_cell_bound Q h H M M1 B)
  have A:∀ᵐ r ∂endpointMeasure c, (w r:ℂ)*seed 0 0 h ((1-r:ℝ):ℂ)=∑'n,inversionCell w n h r:=
    I.mono fun r hr=>hr.tsum_eq.symm
  have J:AEStronglyMeasurable (fun r=>∑'n,inversionCell w n h r) (endpointMeasure c):=
    (Measurable.tsum (fun n=>(actual_refExp_measurable Q n h).const_mul (complexCoeff h n))).aestronglyMeasurable
  constructor
  · apply (Q.logmass.const_mul (complexLogBound M)).mono' (J.congr (A.mono fun r hr=>hr.symm))
    filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
    have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg P]
    calc
      _≤w r*(complexLogBound M*((-Real.log (1-(1-r)))/(1-r))):=
        mul_le_mul_of_nonneg_left (actual_complex_seed_log_bound h H M M1 B _ Z) P
      _=_:=by rw [show 1-(1-r)=r by ring];ring
  · unfold complexEndpointInversion
    rw [integral_congr_ae A,←integral_tsum_of_summable_integral_norm (actual_inversion_cell_integrable Q h H) S]
    simp only [actual_integrated_cell_read]

theorem actual_complex_endpoint_inversion_holomorphic{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w):
    DifferentiableOn ℂ (complexEndpointInversion c w) complexHalfPlane:=by
  intro h H
  let M:=‖h‖+1
  let U:=complexHalfPlane∩Metric.ball 0 M
  have O:IsOpen U:=actual_halfPlane_open.inter Metric.isOpen_ball
  have T:h∈U:=⟨H,by dsimp [M];rw [Metric.mem_ball,dist_zero_right];linarith⟩
  have M1:1≤M:=by dsimp [M];linarith [norm_nonneg h]
  have S:Summable (fun n=>complexLogBound M*refMoment c w n):=
    (actual_reference_moment_summable Q).mul_left _
  have D(n:ℕ):DifferentiableOn ℂ (integratedCell c w n) U:=
    ((actual_complex_coeff_holomorphic n).mul (actual_refExp_integral_holomorphic Q n)).mono inter_subset_left
  have L(n:ℕ)(v:ℂ)(V:v∈U):‖integratedCell c w n v‖≤complexLogBound M*refMoment c w n:=by
    have B:‖v‖≤M:=by
      have E:=V.2
      rw [Metric.mem_ball,dist_zero_right] at E
      exact E.le
    rw [actual_integrated_cell_read]
    exact (norm_integral_le_integral_norm _).trans (actual_integrated_cell_bound Q v V.1 M M1 B n)
  have F:=Complex.differentiableOn_tsum_of_summable_norm S D O L
  have E:DifferentiableOn ℂ (complexEndpointInversion c w) U:=
    F.congr (fun v hv=>(actual_complex_endpoint_inversion_sum Q v hv.1).2)
  exact (E.differentiableAt (O.mem_nhds T)).differentiableWithinAt

#print axioms actual_complex_endpoint_inversion_sum
#print axioms actual_complex_endpoint_inversion_holomorphic
end AdS5CFT4.SUSY.ComplexSpin
