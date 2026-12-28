import AdS5CFT4.Gauge.OpticalImaginaryEndpoint
import AdS5CFT4.Gauge.STUOpticalRealHorShift
import AdS5CFT4.Gauge.STUOpticalAllUnique
import AdS5CFT4.Gauge.STUOpticalDCMatch
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.OpticalEndpoint
open scoped Topology
set_option maxHeartbeats 400000

theorem opt_real_zero_horizon_state{Q:Charge}{h ω:ℝ}(U:Ingoing Q h (STUOptical.freq ω) 0)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0):∀u∈exterior,U.state u=0:=by
  let s:=STUOptical.freq ω
  let A:=optHorOp Q h s
  let c:ℂ:= -(2*s/(optB Q h 1:ℂ))
  have bp:=optB_pos hp qp temp (u:=1) (by norm_num)
  have sn:s≠0:=mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr wn)
  have cn:c≠0:=neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) sn) (ofReal_ne_zero.mpr bp.ne'))
  have hc:c.re=0:=by simp [c,s,STUOptical.freq,Complex.div_ofReal_re,Complex.mul_re]
  let P:End OState:=c⁻¹ • A 0
  have Square(v:OState):A 0 (A 0 v)=c • A 0 v:=opt_hor_residue_square hp qp temp s v
  have Idem(v:OState):P (P v)=P v:=by
    change c⁻¹ • A 0 (c⁻¹ • A 0 v)=c⁻¹ • A 0 v
    rw [map_smul,Square,smul_smul (c⁻¹) c,inv_mul_cancel₀ cn,one_smul]
  have PA(v:OState):c • P v=A 0 v:=by
    change c • (c⁻¹ • A 0 v)=_
    rw [smul_smul,mul_inv_cancel₀ cn,one_smul]
  obtain ⟨B,BA,δ,δp,BE⟩:=analytic_divided_difference (opt_horizon_analytic hp qp temp s)
  obtain ⟨η,ηp,HB⟩:=Metric.continuousAt_iff.mp BA.continuousAt 1 zero_lt_one
  let d:=min 1 (min δ η)
  have dp:0<d:=lt_min one_pos (lt_min δp ηp)
  have d1:d≤1:=min_le_left ..
  have dδ:d≤δ:=(min_le_right ..).trans (min_le_left ..)
  have dη:d≤η:=(min_le_right ..).trans (min_le_right ..)
  have Bound(x:ℝ)(hx:x∈Ioo 0 d):‖B x‖≤‖B 0‖+1:=by
    have X:dist x 0<η:=by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hx.1];exact hx.2.trans_le dη
    have T:=HB X
    rw [dist_eq_norm] at T
    have G:=norm_add_le (B x-B 0) (B 0)
    rw [sub_add_cancel] at G
    linarith
  let v(x:ℝ):OState:=U.state (1-x)
  have J(x:ℝ)(hx:x∈Ioo 0 d):HasDerivAt v ((c/(x:ℂ)) • P (v x)+B x (v x)) x:=by
    have X:1-x∈exterior:=⟨by linarith [hx.2.trans_le d1],by linarith [hx.1]⟩
    have D:HasDerivAt v ((-1:ℝ) • optEFOperator Q h s (1-x) (v x)) x:=(U.evolution (1-x) X).scomp x ((hasDerivAt_id' x).const_sub 1)
    have DD:HasDerivAt v ((x⁻¹:ℝ) • A x (v x)) x:=by
      apply D.congr_deriv
      change (-1:ℝ) • ((-(1-(1-x))⁻¹:ℝ) • (opticalOp Q (optHorCoeff Q h s (1-x)) (v x)))=_
      rw [show 1-(1-x)=x by ring,smul_smul,neg_one_mul,neg_neg]
      rfl
    have N:‖x‖<δ:=by rw [Real.norm_eq_abs,abs_of_pos hx.1];exact hx.2.trans_le dδ
    have E:A x=A 0+x • B x:=by simpa only [zero_add] using BE x N
    apply DD.congr_deriv
    rw [E]
    change (x⁻¹:ℝ) • (A 0 (v x)+x • B x (v x))=_
    rw [smul_add,smul_smul,inv_mul_cancel₀ hx.1.ne',one_smul,←PA]
    congr 1
    calc
      (x⁻¹:ℝ) • (c • P (v x))=((x⁻¹:ℝ) • c) • P (v x):=(smul_assoc _ _ _).symm
      _=_:=by congr 1;simp [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  have H:Tendsto (fun x:ℝ=>1-x) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:Continuous (fun x:ℝ=>1-x):=continuous_const.sub continuous_id
      simpa only [sub_zero] using C.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x (hx:0<x);exact sub_lt_self _ hx
  have L:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have Z:optHorSeed Q h (STUOptical.freq ω) (0:CVec)=0:=by
      apply Prod.ext
      · rfl
      · funext i; simp [optHorSeed,Pi.zero_apply]
    have T:=U.horizon.comp H
    rw [Z] at T
    exact T
  obtain ⟨ε,ep,ed,Z⟩:=imaginary_residue_endpoint_zero P Idem hc (K:=‖B 0‖+1) (by positivity) dp Bound J L
  let u0:=1-ε/2
  have R0:u0∈exterior:=⟨by unfold u0;linarith [ed.trans d1],by unfold u0;linarith⟩
  have Z0:U.state u0=0:=Z (ε/2) ⟨by positivity,by linarith⟩
  let M:ℝ→OState→L[ℝ]OState:=fun u=>(optEFOperator Q h s u).restrictScalars ℝ
  have C:ContinuousOn M exterior:=(ContinuousLinearMap.continuous_restrictScalars ℝ : Continuous (fun A:End OState=>A.restrictScalars ℝ)).comp_continuousOn (opt_ef_cont hp qp temp s)
  have F(u:ℝ)(hu:u∈exterior):HasDerivAt (fun _ : ℝ=>(0:OState)) (M u 0) u:=by rw [map_zero];exact hasDerivAt_const u 0
  exact AdS5CFT4.Gauge.CompactLinear.open_linear_unique C R0 U.state (fun _=>0) (fun u hu=>U.evolution u hu) F Z0
#print axioms opt_real_zero_horizon_state
end AdS5CFT4.Gauge.STUOpticalAll
