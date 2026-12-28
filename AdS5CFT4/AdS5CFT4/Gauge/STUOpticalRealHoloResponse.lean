import AdS5CFT4.Gauge.STUOpticalRealFlux
import AdS5CFT4.Gauge.STUOpticalRealHoloIngoing
import AdS5CFT4.Gauge.STUOpticalHoloResponse
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped BigOperators
variable {K V:Set ℂ}[CompactSpace K]
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

theorem opt_combo_sourcefree_zero_closed{Q:Charge}{h:ℝ}{s:ℂ}(B:(j:Fin 3)→Ingoing Q h s (optUnit j))(c:CVec)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0≤s.re)(sn:s≠0)
    (D:∀j:Fin 3,OpticalUVData (allCanonical (B j) hp qp temp))
    (H:(optComboUV B c hp qp temp D).src=0):c=0:=by
  by_cases p:0<s.re
  · exact opt_combo_sourcefree_zero B c hp qp temp p D H
  · have E:s.re=0:=le_antisymm (le_of_not_gt p) hs
    have N:s.im≠0:=by intro I;apply sn;apply Complex.ext <;>simp [E,I]
    have F:s=STUOptical.freq s.im:=by apply Complex.ext <;>simp [STUOptical.freq,E]
    obtain ⟨ω,wn,rfl⟩:∃ω:ℝ,ω≠0∧s=STUOptical.freq ω:=⟨s.im,N,F⟩
    exact opt_real_sourcefree_seed_zero (optCombo B c) hp qp temp wn (optComboUV B c hp qp temp D) H
theorem actual_holo_optical_response_from_basis(VK:V⊆K)(hV:IsOpen V){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(G:(i:Fin 3)→HoloIngoing VK Q h (optUnit i))(Kernel:∀(q:K)(B:(j:Fin 3)→Ingoing Q h (q:ℂ) (optUnit j))(c:CVec)(D:∀j,OpticalUVData (allCanonical (B j) hp qp temp)),(optComboUV B c hp qp temp D).src=0→c=0):
    ∃R:Holo K V (End CVec),∀q:K,∀j:CVec,∃c:CVec,∃U:Ingoing Q h (q:ℂ) c,∃D:OpticalUVData (allCanonical U hp qp temp),
      D.src=j∧D.resp=(R.1 q) j∧(j≠0→c≠0):=by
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
    funext i
    rw [Finset.sum_apply]
    change (∑j:Fin 3,x j*((C j).1 q).1 i)=∑j:Fin 3,x j*(D q j).src i
    apply Finset.sum_congr rfl
    intro j _;rw [DS]
  have BB (q:K)(x:CVec):B.1 q x=(optComboUV (U q) x hp qp temp (D q)).resp:=by
    unfold B;rw [holo_read_op]
    funext i
    rw [Finset.sum_apply]
    change (∑j:Fin 3,x j*((C j).1 q).2 i)=∑j:Fin 3,x j*(D q j).resp i
    apply Finset.sum_congr rfl
    intro j _;rw [DB]
  have SU (q:K):IsUnit (S.1 q):=by
    apply end_unit_of_injective
    intro x y H
    apply sub_eq_zero.mp
    apply Kernel q (U q) (x-y) (D q)
    have Z:S.1 q (x-y)=0:=by rw [map_sub,H,sub_self]
    exact (SS q (x-y)).symm.trans Z
  let SI:=holoInverse VK hV S SU
  let R:=holoOp (holoPostCLM (ContinuousLinearMap.compL ℂ CVec CVec CVec) B) SI
  refine ⟨R,?_⟩
  intro q j
  let a:=(SI.1 q) j
  let M:=optCombo (U q) a
  let E:=optComboUV (U q) a hp qp temp (D q)
  have H:S.1 q a=j:=by
    change S.1 q (Ring.inverse (S.1 q) j)=j
    exact congrArg (fun T:End CVec=>T j) (Ring.mul_inverse_cancel _ (SU q))
  have RR:R.1 q=(B.1 q).comp (SI.1 q):=by
    change (holoOp (holoPostCLM (ContinuousLinearMap.compL ℂ CVec CVec CVec) B) SI).1 q=_
    rw [holo_op_read,holo_post_read];rfl
  have BB0:E.resp=R.1 q j:=(BB q a).symm.trans (congrArg (fun T:End CVec=>T j) RR.symm)
  refine ⟨a,M,E,(SS q a).symm.trans H,BB0,?_⟩
  intro jn a0;rw [a0,map_zero] at H;exact jn H.symm
theorem actual_holo_optical_response_closed(VK:V⊆K)(hV:IsOpen V)(Nonneg:∀q:K,0≤(q:ℂ).re)(Nonzero:∀q:K,(q:ℂ)≠0){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    ∃R:Holo K V (End CVec),∀q:K,∀j:CVec,∃c:CVec,∃U:Ingoing Q h (q:ℂ) c,∃D:OpticalUVData (allCanonical U hp qp temp),D.src=j∧D.resp=(R.1 q) j∧(j≠0→c≠0):=by
  classical
  let G (i:Fin 3):HoloIngoing VK Q h (optUnit i):=(actual_holo_global_ingoing_nonnegative VK hV Nonneg hp qp temp (optUnit i)).some
  apply actual_holo_optical_response_from_basis VK hV hp qp temp G
  intro q B c D H
  exact opt_combo_sourcefree_zero_closed B c hp qp temp (Nonneg q) (Nonzero q) D H
#print axioms actual_holo_optical_response_closed
end AdS5CFT4.Gauge.STUOpticalAll
