import AdS5CFT4.Gauge.STUOpticalLocalInvert
import AdS5CFT4.Gauge.STUOpticalZeroDrude
import Mathlib.Analysis.Calculus.DSlope
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

theorem actual_optical_axis_crossing{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s0:ℂ}(hs:s0.re=0):
    ∃R:ℂ→End CVec,AnalyticAt ℂ R s0∧(∀ᶠ z in 𝓝 s0,OpticalRead hp qp temp z (R z))∧
      (∀ᶠ z in 𝓝[{z:ℂ|0<z.re}] s0,R z=actualOpticalResponse hp qp temp z):=by
  have bp:=optB_pos hp qp temp (u:=1) (by norm_num)
  let r:=optB Q h 1/4
  have rp:0<r:=by unfold r;positivity
  let K:Set ℂ:=Metric.closedBall s0 r
  let V:Set ℂ:=Metric.ball s0 r
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_closedBall s0 r)
  have VK:V⊆K:=Metric.ball_subset_closedBall
  have hV:IsOpen V:=Metric.isOpen_ball
  have SP (q:K):-optB Q h 1/2<(q:ℂ).re:=by
    have B:‖(q:ℂ)-s0‖≤r:=by simpa only [K,Metric.mem_closedBall,dist_eq_norm] using q.property
    have E:=Complex.abs_re_le_norm ((q:ℂ)-s0)
    rw [Complex.sub_re,hs,sub_zero] at E
    have F:= (abs_le.mp (E.trans B)).1
    unfold r at F
    linarith
  let G (i:Fin 3):HoloIngoing VK Q h (optUnit i):=(actual_holo_global_ingoing_strip VK hV hp qp temp SP (optUnit i)).some
  have zV:s0∈V:=by simp [V,Metric.mem_ball,rp]
  obtain ⟨R,A,F⟩:=actual_holo_response_local_invert VK hV zV (by rw [hs]) hp qp temp G
  refine ⟨R,A,F,?_⟩
  filter_upwards [F.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z H (hz:0<z.re)
  exact optical_read_unique hp qp temp hz H (actualOpticalResponse_read hp qp temp hz)

theorem actual_zero_optical_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    ∃R:ℂ→End CVec,AnalyticAt ℂ R 0∧R 0=zeroReadCLM Q∧
      (∀ᶠ z in 𝓝 (0:ℂ),OpticalRead hp qp temp z (R z))∧(∀ᶠ z in 𝓝[{z:ℂ|0<z.re}] 0,R z=actualOpticalResponse hp qp temp z):=by
  obtain ⟨R,A,F,E⟩:=actual_optical_axis_crossing hp qp temp (s0:=0) Complex.zero_re
  refine ⟨R,A,?_,F,E⟩
  apply ContinuousLinearMap.ext;intro j
  obtain ⟨c,U,D,S,T⟩:=F.self_of_nhds j
  let P:STUOptical.Params:=⟨Q,h,hp,qp,temp⟩
  obtain ⟨B,BS,BR⟩:=actual_zero_static_data P j
  exact T.symm.trans ((actual_optical_static_response_unique U (zeroOldIngoing P j) hp qp temp D B (S.trans BS.symm)).trans BR)

theorem actual_optical_laurent{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(G:ℝ):
    ∃F:ℂ→End CVec,AnalyticAt ℂ F 0∧
      ∀ᶠ z in 𝓝[{z:ℂ|0<z.re}] 0,actualOpticalConductivity hp qp temp G z=z⁻¹ • zeroDrudeRead Q G+F z:=by
  obtain ⟨R,A,Z,F,E⟩:=actual_zero_optical_analytic hp qp temp
  let a:ℂ:=-(((16*Real.pi*G:ℝ):ℂ)⁻¹)
  let U (z:ℂ):End CVec:=a • dslope R 0 z
  have UA:AnalyticAt ℂ U 0:=by
    let L:End CVec→L[ℂ]End CVec:=a • ContinuousLinearMap.id ℂ (End CVec)
    exact (L.analyticAt _).comp (A.dslope 0)
  refine ⟨U,UA,?_⟩
  filter_upwards [E,self_mem_nhdsWithin] with z H (hz:0<z.re)
  have n:z≠0:=by intro F;rw [F,Complex.zero_re] at hz;exact (lt_irrefl _ hz)
  unfold actualOpticalConductivity
  rw [←H]
  change (-(((16*Real.pi*G:ℝ):ℂ)⁻¹*z⁻¹)) • R z = z⁻¹ • (a • zeroReadCLM Q)+a • dslope R 0 z
  rw [dslope_of_ne _ n,slope_def_module,sub_zero,←Z,←neg_mul]
  change (a*z⁻¹) • R z = z⁻¹ • (a • R 0)+a • (z⁻¹ • (R z-R 0))
  rw [smul_smul,smul_smul,smul_sub,mul_comm z⁻¹ a]
  abel
#print axioms actual_optical_axis_crossing
#print axioms actual_zero_optical_analytic
#print axioms actual_optical_laurent
end AdS5CFT4.Gauge.STUOpticalAll
