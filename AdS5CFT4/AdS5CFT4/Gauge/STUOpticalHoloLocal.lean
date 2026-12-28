import AdS5CFT4.Gauge.STUOpticalHoloResponse
import Mathlib.Analysis.Complex.CauchyIntegral
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

def OpticalRead{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(R:End CVec):Prop:=
  ∀j:CVec,∃c:CVec,∃U:Ingoing Q h s c,∃D:OpticalUVData (allCanonical U hp qp temp),D.src=j∧D.resp=R j

theorem actual_optical_local_holo{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    {s0:ℂ}(hs:0<s0.re):∃R:ℂ→End CVec,AnalyticAt ℂ R s0∧∀ᶠ s in 𝓝 s0,OpticalRead hp qp temp s (R s):=by
  let r:=s0.re/2
  have rp:0<r:=by unfold r;positivity
  let K:Set ℂ:=Metric.closedBall s0 r
  let V:Set ℂ:=Metric.ball s0 r
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_closedBall s0 r)
  have VK:V⊆K:=Metric.ball_subset_closedBall
  have hV:IsOpen V:=Metric.isOpen_ball
  have Pos (q:K):0<(q:ℂ).re:=by
    have B:‖(q:ℂ)-s0‖≤r:=by simpa only [K,Metric.mem_closedBall,dist_eq_norm] using q.property
    have E:=Complex.abs_re_le_norm ((q:ℂ)-s0)
    rw [Complex.sub_re] at E
    have F : -r≤(q:ℂ).re-s0.re := (abs_le.mp (E.trans B)).1
    unfold r at F;linarith
  have zV:s0∈V:=by simp [V,Metric.mem_ball,rp]
  obtain ⟨R,F⟩:=actual_holo_optical_response VK hV Pos hp qp temp
  have A:DifferentiableOn ℂ (extend R.1) V:=R.2
  refine ⟨extend R.1,A.analyticAt (hV.mem_nhds zV),?_⟩
  filter_upwards [hV.mem_nhds zV] with s hs'
  rw [extend_mem _ (VK hs')]
  exact F ⟨s,VK hs'⟩
#print axioms actual_optical_local_holo
end AdS5CFT4.Gauge.STUOpticalAll
