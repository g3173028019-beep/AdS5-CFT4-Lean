import AdS5CFT4.Gauge.STUOpticalHoloUVMatch
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology
variable {K V:Set ℂ}[CompactSpace K]
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

theorem actual_holo_uv_data{VK:V⊆K}(hV:IsOpen V){Q:Charge}{h:ℝ}{c:CVec}(G:HoloIngoing VK Q h c)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    ∃C:Holo K V OState,∀q:K,∃D:OpticalUVData (canonical (ingoingEF (holo_ingoing_at G q) hp qp temp) hp qp temp),
      D.src=(C.1 q).1∧D.resp=(C.1 q).2:=by
  obtain ⟨Y,dY,YA,Y0,δ,dp,J⟩:=actual_holo_uv_fundamental VK hV hp qp temp
  obtain ⟨η,ep,I⟩:=actual_holo_uv_near_units VK YA Y0
  let d:=min 1 (min δ η)
  have d0:0<d:=lt_min one_pos (lt_min dp ep)
  have d1:d≤1:=min_le_left ..
  have dδ:d≤δ:=(min_le_right ..).trans (min_le_left ..)
  have dη:d≤η:=(min_le_right ..).trans (min_le_right ..)
  let r0:=d/2
  have R:r0∈Ioo (0:ℝ) d:=⟨by unfold r0;positivity,by unfold r0;linarith⟩
  have U:∀q:K,IsUnit ((Y r0).1 q):=I r0 (by rw [Real.norm_eq_abs,abs_of_pos R.1];exact R.2.trans_le dη)
  let b:=holoCanonicalState G r0
  let x:=holoOp (holoInverse VK hV (Y r0) U) b
  let C:=x-Real.log r0 • holoOp (holoUV VK Q h 0) x
  refine ⟨C,?_⟩
  intro q
  let m:=canonical (ingoingEF (holo_ingoing_at G q) hp qp temp) hp qp temp
  let Yq:=fun t=>(Y t).1 q
  let dYq:=fun t=>(dY t).1 q
  let N:=optUVOp Q h (q:ℂ) 0
  let cq:=C.1 q
  have N0:∀v:OState,N (N v)=0:=opt_uv_nilpotent Q h hp (q:ℂ)
  have YqA:AnalyticAt ℝ Yq 0:=((evalCLM (V:=V) (E:=End OState) q).restrictScalars ℝ).analyticAt _ |>.comp YA
  have Yq0:Yq 0=1:=by unfold Yq;rw [Y0];rfl
  have YqJ(t:ℝ)(ht:t∈Ioo 0 d):HasDerivAt Yq (dYq t) t∧t • dYq t=(optUVOp Q h (q:ℂ) t).comp (Yq t)-(Yq t).comp N:=by
    have H:=J t (by rw [Real.norm_eq_abs,abs_of_pos ht.1];exact ht.2.trans_le dδ)
    refine ⟨((evalCLM (V:=V) (E:=End OState) q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t H.1,H.2 q⟩
  have C0:cq=x.1 q-Real.log r0 • N (x.1 q):=by
    change x.1 q-Real.log r0 • (holoOp (holoUV VK Q h 0) x).1 q=_
    have H:(holoOp (holoUV VK Q h 0) x).1 q=N (x.1 q):=by rw [holo_op_read,holo_uv_read]
    rw [H]
  have Z:N cq=N (x.1 q):=by
    let L:=N.restrictScalars ℝ
    rw [C0]
    change L (x.1 q-Real.log r0 • N (x.1 q))=_
    rw [map_sub,map_smul]
    change N (x.1 q)-Real.log r0 • N (N (x.1 q))=_
    rw [N0,smul_zero,sub_zero]
  have C1:cq+Real.log r0 • N cq=x.1 q:=by rw [Z,C0];abel
  have X:Yq r0 (x.1 q)=b.1 q:=by
    change (Y r0).1 q ((holoOp (holoInverse VK hV (Y r0) U) b).1 q)=_
    rw [holo_op_read]
    change (Y r0).1 q (Ring.inverse ((Y r0).1 q) (b.1 q))=b.1 q
    exact congrArg (fun A:End OState=>A (b.1 q)) (Ring.mul_inverse_cancel _ (U q))
  have M:nilpotentMode Yq N cq r0=(m.U r0,m.J r0):=by
    unfold nilpotentMode
    rw [C1,X]
    exact holo_canonical_read G hp qp temp q ⟨R.1,R.2.trans_le d1⟩
  exact actual_uv_matched_data m hp qp temp YqA Yq0 d0 d1 R cq YqJ M
#print axioms actual_holo_uv_data
end AdS5CFT4.Gauge.STUOpticalAll
