import AdS5CFT4.Gauge.STUOpticalHoloUVFundamental
import AdS5CFT4.Gauge.STUOpticalAllUVData
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

theorem actual_uv_matched_data{Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){Y dY:ℝ→End OState}(YA:AnalyticAt ℝ Y 0)(Y0:Y 0=1)
    {d r0:ℝ}(dp:0<d)(d1:d≤1)(R:r0∈Ioo 0 d)(c:OState)
    (J:∀t∈Ioo 0 d,HasDerivAt Y (dY t) t∧t • dY t=(optUVOp Q h s t).comp (Y t)-(Y t).comp (optUVOp Q h s 0))
    (M:nilpotentMode Y (optUVOp Q h s 0) c r0=(m.U r0,m.J r0)):
    ∃D:OpticalUVData m,D.src=c.1∧D.resp=c.2:=by
  let A:=optUVOp Q h s
  let N:=A 0
  let v:=fun t:ℝ=>(m.U t,m.J t)
  let f:=nilpotentMode Y N c
  let B(t:ℝ):OState→L[ℝ]OState:=(t⁻¹:ℝ) • (A t).restrictScalars ℝ
  have C:ContinuousOn B (Ioo 0 d):=by
    intro t ht
    have H:=optical_op_analytic Q (opt_uv_coeff_analytic hp qp temp ⟨ht.1.le,ht.2.trans_le d1⟩ s)
    have X:=((ContinuousLinearMap.continuous_restrictScalars ℝ : Continuous (fun M:End OState=>M.restrictScalars ℝ)).continuousAt.comp H.continuousAt)
    exact ((continuousAt_inv₀ ht.1.ne').smul X).continuousWithinAt
  have F(t:ℝ)(ht:t∈Ioo 0 d):HasDerivAt f (B t (f t)) t:=nilpotent_mode_jet N (opt_uv_nilpotent Q h hp s) c ht.1 (J t ht).1 (J t ht).2
  have W(t:ℝ)(ht:t∈Ioo 0 d):HasDerivAt v (B t (v t)) t:=opt_canonical_uv_ode m hp qp temp ⟨ht.1,ht.2.trans_le d1⟩
  have EQ:=AdS5CFT4.Gauge.CompactLinear.open_linear_unique C R v f W F M.symm
  have L:Tendsto (fun t=>v t-Real.log t • N c) (𝓝[>] (0:ℝ)) (𝓝 c):=by
    apply (nilpotent_mode_uv_limit YA Y0 N c).congr'
    filter_upwards [Ioo_mem_nhdsGT dp] with t ht
    change f t-Real.log t • N c=v t-Real.log t • N c
    rw [EQ ht]
  change Tendsto (fun t=>(m.U t,m.J t)-Real.log t • optUVOp Q h s 0 c) _ _ at L
  rw [opt_uv_residue Q h hp s c] at L
  have U (i:Fin 3):Continuous (fun z:OState=>z.1 i):=(continuous_apply i).comp continuous_fst
  have P (i:Fin 3):Continuous (fun z:OState=>z.2 i):=(continuous_apply i).comp continuous_snd
  refine ⟨⟨c.1,c.2,?_,?_⟩,rfl,rfl⟩
  · intro i;simpa [Function.comp_def,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply] using (U i).continuousAt.tendsto.comp L
  · intro i;simpa [Function.comp_def,Pi.sub_apply,Pi.smul_apply] using (P i).continuousAt.tendsto.comp L

variable {K V:Set ℂ}[CompactSpace K]
def holoOptMultiplier(VK:V⊆K)(Q:Charge)(h u:ℝ):Holo K V (End OState):=by
  have C:Continuous (fun q:K=>multiplier Q h (q:ℂ) u):=by unfold multiplier;fun_prop
  refine ⟨⟨fun q=>multiplier Q h (q:ℂ) u • (1:End OState),C.smul continuous_const⟩,?_⟩
  have E:Differentiable ℂ (fun z:ℂ=>multiplier Q h z u):=by unfold multiplier;fun_prop
  change DifferentiableOn ℂ (extend (⟨fun q=>multiplier Q h (q:ℂ) u • (1:End OState),C.smul continuous_const⟩:C(K,End OState))) V
  apply (E.smul (differentiable_const (1:End OState))).differentiableOn.congr
  intro z hz;rw [extend_mem _ (VK hz)];rfl

def holoCanonicalState{VK:V⊆K}{Q:Charge}{h:ℝ}{c:CVec}(G:HoloIngoing VK Q h c)(u:ℝ):Holo K V OState:=holoOp (holoOptMultiplier VK Q h u) (G.state u)
theorem holo_canonical_read{VK:V⊆K}{Q:Charge}{h:ℝ}{c:CVec}(G:HoloIngoing VK Q h c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(q:K){u:ℝ}(hu:u∈exterior):
    let m:=canonical (ingoingEF (holo_ingoing_at G q) hp qp temp) hp qp temp
    (holoCanonicalState G u).1 q=(m.U u,m.J u):=by
  dsimp only
  unfold holoCanonicalState
  rw [holo_op_read]
  change multiplier Q h (q:ℂ) u • (G.state u).1 q=_
  apply Prod.ext
  · funext i;rfl
  · funext i
    change multiplier Q h (q:ℂ) u*((G.state u).1 q).2 i=multiplier Q h (q:ℂ) u*efMomentum Q h (q:ℂ) (ingoingEF (holo_ingoing_at G q) hp qp temp).a (ingoingEF (holo_ingoing_at G q) hp qp temp).da u i
    exact congrArg (fun z:ℂ=>multiplier Q h (q:ℂ) u*z) (opt_momentum_read hp qp temp hu (q:ℂ) ((G.state u).1 q) i).symm
#print axioms actual_uv_matched_data
#print axioms holo_canonical_read
end AdS5CFT4.Gauge.STUOpticalAll
