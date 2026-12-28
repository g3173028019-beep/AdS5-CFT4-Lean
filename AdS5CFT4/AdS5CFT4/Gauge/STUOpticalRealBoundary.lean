import AdS5CFT4.Gauge.STUOpticalRealHoloResponse
import AdS5CFT4.Gauge.STUOpticalHoloGlobal
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

theorem actual_optical_real_boundary{Q:Charge}{h ω:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0):
    ∃R:End CVec,Tendsto (actualOpticalResponse hp qp temp) (𝓝[{z:ℂ|0<z.re}] (STUOptical.freq ω)) (𝓝 R)∧
      ∀j:CVec,∃c:CVec,∃U:Ingoing Q h (STUOptical.freq ω) c,∃D:OpticalUVData (allCanonical U hp qp temp),
        D.src=j∧D.resp=R j∧(j≠0→c≠0):=by
  let s0:=STUOptical.freq ω
  have sn:s0≠0:=mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr wn)
  have sr:s0.re=0:=by unfold s0 STUOptical.freq;simp [Complex.mul_re]
  let r:=‖s0‖/2
  have rp:0<r:=by unfold r;exact div_pos (norm_pos_iff.mpr sn) (by norm_num)
  let P:Set ℂ:={z|0<z.re}
  let K:Set ℂ:=Metric.closedBall s0 r∩{z:ℂ|0≤z.re}
  let V:Set ℂ:=Metric.ball s0 r∩P
  have KK:IsCompact K:=(isCompact_closedBall s0 r).inter_right (isClosed_le continuous_const Complex.continuous_re)
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp KK
  have VK:V⊆K:=fun z hz=>⟨Metric.ball_subset_closedBall hz.1,(show 0<z.re from hz.2).le⟩
  have hV:IsOpen V:=Metric.isOpen_ball.inter (Complex.isOpen_re_gt 0)
  have NP (q:K):0≤(q:ℂ).re:=q.property.2
  have NZ (q:K):(q:ℂ)≠0:=by
    intro Z
    have L:dist (q:ℂ) s0≤r:=q.property.1
    rw [Z,dist_zero_left] at L
    unfold r at L;linarith [norm_pos_iff.mpr sn]
  have sK:s0∈K:=⟨Metric.mem_closedBall_self rp.le,by change 0≤s0.re;rw [sr]⟩
  obtain ⟨R,F⟩:=actual_holo_optical_response_closed VK hV NP NZ hp qp temp
  let R0:=R.1 ⟨s0,sK⟩
  refine ⟨R0,?_,?_⟩
  · have C:ContinuousOn (extend R.1) K:=by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have E:K.domRestrict (extend R.1)=(R.1:K→End CVec):=by funext q;exact extend_mem R.1 q.property
      rw [E];exact R.1.continuous
    have M:K∈𝓝[P] s0:=by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds s0 rp)] with z (hz:z∈P) hb
      exact ⟨Metric.ball_subset_closedBall hb,(show 0<z.re from hz).le⟩
    have L:=(C s0 sK).tendsto.mono_left (nhdsWithin_le_of_mem M)
    rw [extend_mem _ sK] at L
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin,M] with z (hz:z∈P) hK
    rw [extend_mem _ hK]
    have A:OpticalRead hp qp temp z (R.1 ⟨z,hK⟩):=by
      intro j
      obtain ⟨c,U,D,S,E,H⟩:=F ⟨z,hK⟩ j
      exact ⟨c,U,D,S,E⟩
    exact optical_read_unique hp qp temp hz A (actualOpticalResponse_read hp qp temp hz)
  · exact F ⟨s0,sK⟩
#print axioms actual_optical_real_boundary
end AdS5CFT4.Gauge.STUOpticalAll
