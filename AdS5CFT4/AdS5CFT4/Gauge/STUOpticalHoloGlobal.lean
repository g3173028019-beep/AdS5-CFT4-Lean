import AdS5CFT4.Gauge.STUOpticalHoloLocal
import AdS5CFT4.Gauge.STUOpticalAllUnique
import Mathlib.Analysis.Complex.HalfPlane
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

theorem optical_data_response_eq{Q:Charge}{h:ℝ}{s:ℂ}{c d:CVec}(U:Ingoing Q h s c)(V:Ingoing Q h s d)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re)
    (D:OpticalUVData (allCanonical U hp qp temp))(E:OpticalUVData (allCanonical V hp qp temp))(S:D.src=E.src):D.resp=E.resp:=by
  have F:=actual_optical_same_source_unique U V hp qp temp hs D E S
  funext i
  apply tendsto_nhds_unique_of_eventuallyEq (D.momentumLimit i) (E.momentumLimit i)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
  have J {a:CVec}(W:Ingoing Q h s a):(allCanonical W hp qp temp).J u i=multiplier Q h s u*(W.state u).2 i:=by
    change multiplier Q h s u*efMomentum Q h s (ingoingEF W hp qp temp).a (ingoingEF W hp qp temp).da u i=_
    exact congrArg (fun z:ℂ=>multiplier Q h s u*z) (opt_momentum_read hp qp temp hu s (W.state u) i)
  rw [J U,J V,F hu,S]
theorem optical_read_unique{Q:Charge}{h:ℝ}{s:ℂ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re)
    {R T:End CVec}(A:OpticalRead hp qp temp s R)(B:OpticalRead hp qp temp s T):R=T:=by
  apply ContinuousLinearMap.ext;intro j
  obtain ⟨c,U,D,DS,DR⟩:=A j
  obtain ⟨d,V,E,ES,ER⟩:=B j
  exact DR.symm.trans ((optical_data_response_eq U V hp qp temp hs D E (DS.trans ES.symm)).trans ER)
def actualOpticalResponse{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ):End CVec:=by
  classical
  exact if hs:0<s.re then (actual_optical_local_holo hp qp temp hs).choose s else 0

theorem actualOpticalResponse_read{Q:Charge}{h:ℝ}{s:ℂ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re):
    OpticalRead hp qp temp s (actualOpticalResponse hp qp temp s):=by
  classical
  unfold actualOpticalResponse
  rw [dif_pos hs]
  exact (actual_optical_local_holo hp qp temp hs).choose_spec.2.self_of_nhds

theorem actualOpticalResponse_analyticAt{Q:Charge}{h:ℝ}{s:ℂ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re):
    AnalyticAt ℂ (actualOpticalResponse hp qp temp) s:=by
  let L:ℂ→End CVec:=(actual_optical_local_holo hp qp temp hs).choose
  have A:AnalyticAt ℂ L s:=(actual_optical_local_holo hp qp temp hs).choose_spec.1
  have B:∀ᶠ z in 𝓝 s,OpticalRead hp qp temp z (L z):=(actual_optical_local_holo hp qp temp hs).choose_spec.2
  have P:∀ᶠ z in 𝓝 s,0<z.re:=(Complex.isOpen_re_gt 0).mem_nhds hs
  apply A.congr
  filter_upwards [B,P] with z zB zP
  exact optical_read_unique hp qp temp zP zB (actualOpticalResponse_read hp qp temp zP)
theorem actualOpticalResponse_holomorphic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    AnalyticOnNhd ℂ (actualOpticalResponse hp qp temp) {s:ℂ|0<s.re}:=fun _ hs=>actualOpticalResponse_analyticAt hp qp temp hs
#print axioms actualOpticalResponse_read
#print axioms actualOpticalResponse_holomorphic
end AdS5CFT4.Gauge.STUOpticalAll
