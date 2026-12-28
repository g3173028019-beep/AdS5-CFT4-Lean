import AdS5CFT4.Gauge.NullPlaneCutField
import AdS5CFT4.Moduli.D3BlackStress
/-! Exact zero shape response for the selected vacuum null-cut
stationary branch, with independent original Brown–York vacuum
stress. At a common regulated depth cell arbitrary compact boundary
null shapes have identical induced areas; hence the first and
second derivatives of this selected branch area are exactly zero
for all local bump amplitudes and cell sizes. The resulting
classical selected-vacuum QNEC saturation is not a theorem of
global Lorentzian HRT selection or arbitrary-state QNEC. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullPlane
open Real Set Metric MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Moduli.Black
theorem vacuum_curvature {L r:ℝ} (lp:0<L) (rp:0<r) (i j:Bx):
    Bcurv L 0 r i j=inducedB L 0 r i j/L:=by
  rw [Bcurv_components lp rp,inducedB_components]
  have U:lapse L 0 r=(r/L)^2:=by unfold lapse;ring
  have V:lapseD L 0 r=2*r/L^2:=by unfold lapseD;ring
  have W:sqrt (lapse L 0 r)=r/L:=by rw [U,sqrt_sq (by positivity)]
  rw [W,U,V]
  cases i <;>cases j <;>simp only
  all_goals try split_ifs
  all_goals field_simp [lp.ne',rp.ne'] <;>ring
theorem vacuum_trace {L r:ℝ} (lp:0<L) (rp:0<r):Btrace L 0 r=4/L:=by
  have U:lapse L 0 r=(r/L)^2:=by unfold lapse;ring
  unfold Btrace sum4
  simp only [vacuum_curvature lp rp,inducedB_components,ite_true,U,Fin.sum_univ_three]
  field_simp [lp.ne',rp.ne'] <;>ring
theorem actual_vacuum_stress {L G r:ℝ} (lp:0<L) (rp:0<r) (i j:Bx):
    stressB L 0 G r i j=0:=by
  unfold stressB
  rw [vacuum_curvature lp rp,vacuum_trace lp rp]
  ring
def selectedCellEntropy (L G:ℝ) (D:Set ℂ) (bdy:ℂ→ℝ) (cell:Set World):ℝ:=
  (∫q in cell,physicalArea L (cutGraph D bdy) (fun _=>0) q)/(4*G)
theorem physical_cell_shape_constant {D:Set ℂ} {R L G:ℝ} (hD:MeasurableSet D)
    (bd:D⊆closedBall (0:ℂ) R) (lp:0<L) {cell:Set World} (hc:MeasurableSet cell)
    (positive:∀q∈cell,0<q 0) {bdy:ℂ→ℝ} (B:Continuous bdy):
    selectedCellEntropy L G D bdy cell=(∫q in cell,L^3/(q 0)^3)/(4*G):=by
  unfold selectedCellEntropy
  rw [setIntegral_congr_fun hc (fun q hq=>selected_cut_area hD bd B lp q (positive q hq))]
theorem physical_cell_finite {D:Set ℂ} {R L:ℝ} (hD:MeasurableSet D)
    (bd:D⊆closedBall (0:ℂ) R) (lp:0<L) {cell:Set World} (hc:IsCompact cell)
    (positive:∀q∈cell,0<q 0) {bdy:ℂ→ℝ} (B:Continuous bdy):
    IntegrableOn (fun q=>physicalArea L (cutGraph D bdy) (fun _=>0) q) cell:=by
  have C:ContinuousOn (fun q:World=>L^3/(q 0)^3) cell:=
    continuousOn_const.div ((continuous_apply (0:Fin 3)).continuousOn.pow 3)
      (fun q hq=>by change (q 0)^3≠0;exact pow_ne_zero _ (positive q hq).ne')
  apply (C.integrableOn_compact hc).congr
  filter_upwards [ae_restrict_mem (μ:=volume) hc.measurableSet] with q hq
  exact (selected_cut_area hD bd B lp q (positive q hq)).symm
theorem any_local_shape_derivative {D:Set ℂ} {R L G:ℝ} (hD:MeasurableSet D)
    (bd:D⊆closedBall (0:ℂ) R) (lp:0<L) {cell:Set World} (hc:MeasurableSet cell)
    (positive:∀q∈cell,0<q 0) {bump base:ℂ→ℝ} (B:Continuous base) (V:Continuous bump) (s:ℝ):
    HasDerivAt (fun a:ℝ=>selectedCellEntropy L G D (fun p=>base p+a*bump p) cell) 0 s:=by
  have H(a:ℝ):Continuous (fun p=>base p+a*bump p):=B.add (V.const_mul a)
  have E:(fun a:ℝ=>selectedCellEntropy L G D (fun p=>base p+a*bump p) cell)=
    fun _=> (∫q in cell,L^3/(q 0)^3)/(4*G):=by
    funext a;exact physical_cell_shape_constant hD bd lp hc positive (H a)
  rw [E]
  exact hasDerivAt_const _ _
theorem actual_selected_shape_second {D:Set ℂ} {R L G:ℝ} (hD:MeasurableSet D)
    (bd:D⊆closedBall (0:ℂ) R) (lp:0<L) {cell:Set World} (hc:MeasurableSet cell)
    (positive:∀q∈cell,0<q 0) {bump base:ℂ→ℝ} (B:Continuous base) (V:Continuous bump) (s:ℝ):
    deriv (fun a=>deriv (fun c:ℝ=>selectedCellEntropy L G D (fun p=>base p+c*bump p) cell) a) s=0:=by
  have E:(fun a=>deriv (fun c:ℝ=>selectedCellEntropy L G D (fun p=>base p+c*bump p) cell) a)=fun _=>0:=by
    funext a;exact (any_local_shape_derivative hD bd lp hc positive B V a).deriv
  rw [E,deriv_const]
theorem selected_vacuum_QNEC {D:Set ℂ} {R L G r:ℝ} (hD:MeasurableSet D)
    (bd:D⊆closedBall (0:ℂ) R) (lp:0<L) (rp:0<r) {cell:Set World} (hc:MeasurableSet cell)
    (positive:∀q∈cell,0<q 0) {bump base:ℂ→ℝ} (B:Continuous base) (V:Continuous bump) (s:ℝ):
    deriv (fun a=>deriv (fun c:ℝ=>selectedCellEntropy L G D (fun p=>base p+c*bump p) cell) a) s=
      2*π*((stressB L 0 G r .t .t+2*stressB L 0 G r .t (.y 0)+stressB L 0 G r (.y 0) (.y 0))/2):=by
  rw [actual_selected_shape_second hD bd lp hc positive B V]
  simp only [actual_vacuum_stress lp rp,add_zero,mul_zero,zero_div]
def actualBump (p:ℂ):ℝ:=max (1-‖p‖) 0
theorem bump_cont:Continuous actualBump:=by unfold actualBump;fun_prop
theorem bump_outside(p:ℂ)(h:p∉closedBall (0:ℂ) 1):actualBump p=0:=by
  have A:1<‖p‖:=by simpa [Metric.mem_closedBall,dist_zero_right,not_le] using h
  unfold actualBump
  exact max_eq_right (by linarith)
theorem bump_bounded (p:ℂ):‖actualBump p‖≤1:=by
  unfold actualBump
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [norm_nonneg p]) zero_le_one
theorem nonconstant_actual_cut :
    ¬∃ c:ℝ,∀q:World,0<q 0→cutGraph (closedBall (0:ℂ) 1) actualBump q=c:=by
  rintro ⟨c,H⟩
  have L0:=true_boundary_trace isClosed_closedBall.measurableSet bump_cont bump_outside zero_le_one bump_bounded 0 0
  have L1:=true_boundary_trace isClosed_closedBall.measurableSet bump_cont bump_outside zero_le_one bump_bounded 2 0
  have V0:boundaryPoint 0 0=0:=by simp [boundaryPoint]
  have V1:boundaryPoint 2 0=2:=by simp [boundaryPoint]
  rw [V0,show actualBump 0=1 by norm_num [actualBump]] at L0
  rw [V1,show actualBump (2:ℂ)=0 by norm_num [actualBump,Complex.norm_natCast]] at L1
  have E0:(cutField (closedBall (0:ℂ) 1) actualBump 0 0)=ᶠ[𝓝[>] (0:ℝ)] fun _=>c:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have J:=H (![z,0,0]) hz
    exact J
  have E1:(cutField (closedBall (0:ℂ) 1) actualBump 2 0)=ᶠ[𝓝[>] (0:ℝ)] fun _=>c:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have J:=H (![z,2,0]) hz
    exact J
  have A:c=1:=tendsto_nhds_unique tendsto_const_nhds (L0.congr' E0)
  have B:c=0:=tendsto_nhds_unique tendsto_const_nhds (L1.congr' E1)
  linarith
#print axioms nonconstant_actual_cut
#print axioms actual_vacuum_stress
#print axioms actual_selected_shape_second
#print axioms selected_vacuum_QNEC
end AdS5CFT4.Gauge.NullPlane

