import AdS5CFT4.Gauge.STUOpticalZeroRead
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology BigOperators
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

theorem opt_combo_sourcefree_zero_nonnegative{Q:Charge}{h:ℝ}{s:ℂ}(B:(j:Fin 3)→Ingoing Q h s (optUnit j))(c:CVec)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0≤s.re)
    (D:∀j:Fin 3,OpticalUVData (allCanonical (B j) hp qp temp))
    (H:(optComboUV B c hp qp temp D).src=0):c=0:=by
  by_cases sn:s≠0
  · exact opt_combo_sourcefree_zero_closed B c hp qp temp hs sn D H
  · have Z:s=0:=not_ne_iff.mp sn
    subst s
    exact opt_static_sourcefree_seed_zero (optCombo B c) hp qp temp (optComboUV B c hp qp temp D) H

variable {K V:Set ℂ}[CompactSpace K]
theorem actual_holo_optical_response_nonnegative(VK:V⊆K)(hV:IsOpen V)(Nonneg:∀q:K,0≤(q:ℂ).re){Q:Charge}{h:ℝ}
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    ∃R:Holo K V (End CVec),∀q:K,∀j:CVec,∃c:CVec,∃U:Ingoing Q h (q:ℂ) c,∃D:OpticalUVData (allCanonical U hp qp temp),
      D.src=j∧D.resp=(R.1 q) j∧(j≠0→c≠0):=by
  classical
  let G (i:Fin 3):HoloIngoing VK Q h (optUnit i):=(actual_holo_global_ingoing_nonnegative VK hV Nonneg hp qp temp (optUnit i)).some
  apply actual_holo_optical_response_from_basis VK hV hp qp temp G
  intro q B c D H
  exact opt_combo_sourcefree_zero_nonnegative B c hp qp temp (Nonneg q) D H

def zeroReadCLM(Q:Charge):End CVec:=
  (show CVec→ₗ[ℂ]CVec from {
    toFun:=zeroRead Q
    map_add':=by
      intro a b
      funext i
      change zeroRead Q (a+b) i=zeroRead Q a i+zeroRead Q b i
      unfold zeroRead overlapC
      simp [Fin.sum_univ_three]
      ring
    map_smul':=by
      intro z a
      funext i
      change zeroRead Q (z • a) i=z*zeroRead Q a i
      unfold zeroRead overlapC
      simp [Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
      ring }).toContinuousLinearMap

theorem actual_optical_zero_boundary{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    Tendsto (actualOpticalResponse hp qp temp) (𝓝[{z:ℂ|0<z.re}] (0:ℂ)) (𝓝 (zeroReadCLM Q)):=by
  let P:Set ℂ:={z|0<z.re}
  let K:Set ℂ:=Metric.closedBall 0 1∩{z:ℂ|0≤z.re}
  let V:Set ℂ:=Metric.ball 0 1∩P
  have KK:IsCompact K:=(isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const Complex.continuous_re)
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp KK
  have VK:V⊆K:=fun z hz=>⟨Metric.ball_subset_closedBall hz.1,(show 0<z.re from hz.2).le⟩
  have hV:IsOpen V:=Metric.isOpen_ball.inter (Complex.isOpen_re_gt 0)
  have NP (q:K):0≤(q:ℂ).re:=q.property.2
  have zK:(0:ℂ)∈K:=⟨Metric.mem_closedBall_self zero_le_one,by change 0≤(0:ℂ).re;simp⟩
  obtain ⟨R,F⟩:=actual_holo_optical_response_nonnegative VK hV NP hp qp temp
  have RR:R.1 ⟨0,zK⟩=zeroReadCLM Q:=by
    apply ContinuousLinearMap.ext;intro j
    obtain ⟨c,U,D,S,E,N⟩:=F ⟨0,zK⟩ j
    let A:STUOptical.Params:=⟨Q,h,hp,qp,temp⟩
    obtain ⟨B,BS,BR⟩:=actual_zero_static_data A j
    have H:=actual_optical_static_response_unique U (zeroOldIngoing A j) hp qp temp D B (S.trans BS.symm)
    exact E.symm.trans (H.trans BR)
  have C:ContinuousOn (extend R.1) K:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have E:K.domRestrict (extend R.1)=(R.1:K→End CVec):=by funext q;exact extend_mem R.1 q.property
    rw [E];exact R.1.continuous
  have M:K∈𝓝[P] (0:ℂ):=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with z (hz:z∈P) hb
    exact ⟨Metric.ball_subset_closedBall hb,(show 0<z.re from hz).le⟩
  have L:=(C 0 zK).tendsto.mono_left (nhdsWithin_le_of_mem M)
  rw [extend_mem _ zK,RR] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin,M] with z (hz:z∈P) hK
  rw [extend_mem _ hK]
  have A:OpticalRead hp qp temp z (R.1 ⟨z,hK⟩):=by
    intro j
    obtain ⟨c,U,D,S,E,H⟩:=F ⟨z,hK⟩ j
    exact ⟨c,U,D,S,E⟩
  exact optical_read_unique hp qp temp hz A (actualOpticalResponse_read hp qp temp hz)
#print axioms actual_holo_optical_response_nonnegative
#print axioms actual_optical_zero_boundary
end AdS5CFT4.Gauge.STUOpticalAll
