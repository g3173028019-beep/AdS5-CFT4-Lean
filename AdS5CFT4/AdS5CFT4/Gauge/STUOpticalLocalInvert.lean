import AdS5CFT4.Gauge.STUOpticalZeroBoundary
import AdS5CFT4.Gauge.STUOpticalHorizonStrip
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology BigOperators
variable {K V:Set ℂ}[CompactSpace K]
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

theorem actual_holo_response_local_invert(VK:V⊆K)(hV:IsOpen V){s0:ℂ}(zV:s0∈V)(hs:0≤s0.re){Q:Charge}{h:ℝ}
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (G:(i:Fin 3)→HoloIngoing VK Q h (optUnit i)):
    ∃R:ℂ→End CVec,AnalyticAt ℂ R s0∧∀ᶠ z in 𝓝 s0,OpticalRead hp qp temp z (R z):=by
  classical
  let C (i:Fin 3):Holo K V OState:=(actual_holo_uv_data hV (G i) hp qp temp).choose
  let U (q:K) (i:Fin 3):Ingoing Q h (q:ℂ) (optUnit i):=holo_ingoing_at (G i) q
  have P (q:K) (i:Fin 3):∃D:OpticalUVData (allCanonical (U q i) hp qp temp),D.src=((C i).1 q).1∧D.resp=((C i).1 q).2:=
    (actual_holo_uv_data hV (G i) hp qp temp).choose_spec q
  choose D HD using P
  have DS (q:K) (i:Fin 3):(D q i).src=((C i).1 q).1:=(HD q i).1
  have DB (q:K) (i:Fin 3):(D q i).resp=((C i).1 q).2:=(HD q i).2
  let S:=holoReadOp C (ContinuousLinearMap.fst ℂ CVec CVec)
  let B:=holoReadOp C (ContinuousLinearMap.snd ℂ CVec CVec)
  have SS (q:K)(x:CVec):S.1 q x=(optComboUV (U q) x hp qp temp (D q)).src:=by
    unfold S;rw [holo_read_op]
    funext i;rw [Finset.sum_apply]
    change (∑j:Fin 3,x j*((C j).1 q).1 i)=∑j:Fin 3,x j*(D q j).src i
    apply Finset.sum_congr rfl;intro j _;rw [DS]
  have BB (q:K)(x:CVec):B.1 q x=(optComboUV (U q) x hp qp temp (D q)).resp:=by
    unfold B;rw [holo_read_op]
    funext i;rw [Finset.sum_apply]
    change (∑j:Fin 3,x j*((C j).1 q).2 i)=∑j:Fin 3,x j*(D q j).resp i
    apply Finset.sum_congr rfl;intro j _;rw [DB]
  let q0:K:=⟨s0,VK zV⟩
  have SU:IsUnit (S.1 q0):=by
    apply end_unit_of_injective
    intro x y H
    apply sub_eq_zero.mp
    apply opt_combo_sourcefree_zero_nonnegative (U q0) (x-y) hp qp temp hs (D q0)
    have Z:S.1 q0 (x-y)=0:=by rw [map_sub,H,sub_self]
    exact (SS q0 (x-y)).symm.trans Z
  have SA:AnalyticAt ℂ (extend S.1) s0:=S.2.analyticAt (hV.mem_nhds zV)
  have BA:AnalyticAt ℂ (extend B.1) s0:=B.2.analyticAt (hV.mem_nhds zV)
  have T:IsUnit (extend S.1 s0):=by rw [extend_mem _ (VK zV)];exact SU
  obtain ⟨a,ha⟩:=T
  have I:AnalyticAt ℂ Ring.inverse (extend S.1 s0):=by rw [←ha];exact analyticAt_inverse (𝕜:=ℂ) a
  let R (z:ℂ):End CVec:=extend B.1 z*Ring.inverse (extend S.1 z)
  have RA:AnalyticAt ℂ R s0:=BA.mul (I.comp SA)
  refine ⟨R,RA,?_⟩
  have N:∀ᶠ z in 𝓝 s0,IsUnit (extend S.1 z):=SA.continuousAt.eventually (Units.isOpen.mem_nhds (show IsUnit (extend S.1 s0) from ⟨a,ha⟩))
  filter_upwards [hV.mem_nhds zV,N] with z hz hU
  let q:K:=⟨z,VK hz⟩
  have UU:IsUnit (S.1 q):=by rw [extend_mem _ (VK hz)] at hU;exact hU
  intro j
  let x:=Ring.inverse (S.1 q) j
  let M:=optCombo (U q) x
  let E:=optComboUV (U q) x hp qp temp (D q)
  have H:S.1 q x=j:=congrArg (fun T:End CVec=>T j) (Ring.mul_inverse_cancel _ UU)
  refine ⟨x,M,E,(SS q x).symm.trans H,?_⟩
  rw [←BB q x]
  unfold R
  rw [extend_mem _ (VK hz),extend_mem _ (VK hz)]
  rfl
#print axioms actual_holo_response_local_invert
end AdS5CFT4.Gauge.STUOpticalAll
