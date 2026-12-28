import AdS5CFT4.Gauge.STUOpticalHoloIngoing
import AdS5CFT4.Gauge.STUOpticalRealHorShift
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology
variable {K V:Set ℂ}[CompactSpace K]
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000
theorem actual_holo_hor_germ_nonnegative(VK:V⊆K)(hV:IsOpen V)(Nonneg:∀q:K,0≤(q:ℂ).re)
    {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(c:CVec):
    ∃y dy:ℝ→Holo K V OState,AnalyticAt ℝ y 0∧y 0=holoHorSeed VK Q h c∧∃δ>0,
      ∀t:ℝ,‖t‖<δ→HasDerivAt y (dy t) t∧t • dy t=holoOp (holoHor VK Q h t) (y t):=by
  apply holo_fuchs VK hV (holo_hor_analytic VK hp qp temp ⟨le_rfl,zero_lt_one⟩) (holoHorSeed VK Q h c)
  · intro n hn q;rw [holo_hor_read];exact opt_hor_shift_unit_nonnegative hp qp temp (Nonneg q) n hn
  · intro q;rw [holo_hor_read,holo_seed_read];exact opt_hor_seed_zero hp qp temp (q:ℂ) c
theorem actual_holo_global_from_germ(VK:V⊆K)(hV:IsOpen V){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(c:CVec)(Germ:∃y dy:ℝ→Holo K V OState,AnalyticAt ℝ y 0∧y 0=holoHorSeed VK Q h c∧∃δ>0,∀t:ℝ,‖t‖<δ→HasDerivAt y (dy t) t∧t • dy t=holoOp (holoHor VK Q h t) (y t)):Nonempty (HoloIngoing VK Q h c):=by
  letI : CompleteSpace (Holo K V OState):=holo_complete VK hV
  obtain ⟨v,dv,VA,V0,δ,dp,J⟩:=Germ
  let d:=min δ (1/2)
  have d0:0<d:=lt_min dp (by norm_num)
  have d1:d≤1/2:=min_le_right ..
  let f:=fun u:ℝ=>v (1-u)
  let A:ℝ→Holo K V OState→L[ℝ]Holo K V OState:=fun u=>(holoOp (holoEF VK Q h u)).restrictScalars ℝ
  have C:ContinuousOn A exterior:=
    (ContinuousLinearMap.continuous_restrictScalars ℝ : Continuous (fun M:End (Holo K V OState)=>M.restrictScalars ℝ)).comp_continuousOn
      ((holoOpCLM (K:=K) (V:=V) (E:=OState)).continuous.comp_continuousOn (holo_ef_cont VK hp qp temp))
  have F(u:ℝ)(hu:u∈Ioo (1-d) 1):HasDerivAt f (A u (f u)) u:=by
    have xp:0<1-u:=sub_pos.mpr hu.2
    have X:‖1-u‖<δ:=by rw [Real.norm_eq_abs,abs_of_pos xp];exact (show 1-u<d by linarith [hu.1]).trans_le (min_le_left ..)
    have E:=J (1-u) X
    have G:HasDerivAt f ((-1:ℝ) • dv (1-u)) u:=E.1.scomp u ((hasDerivAt_id' u).const_sub 1)
    apply G.congr_deriv
    have B:=congrArg (fun w:Holo K V OState=>(1-u)⁻¹ • w) E.2
    rw [smul_smul,inv_mul_cancel₀ xp.ne',one_smul] at B
    rw [B]
    change (-1:ℝ) • ((1-u)⁻¹ • holoOp (holoHor VK Q h (1-u)) (v (1-u)))=holoOp (holoEF VK Q h u) (f u)
    rw [holo_ef_operator_read,smul_smul,neg_one_mul];rfl
  let r0:=1-d/2
  have R0:r0∈Ioo (1-d) 1:=⟨by unfold r0;linarith,by unfold r0;linarith⟩
  have B:Ioo (1-d) 1⊆exterior:=fun u hu=>⟨by linarith [hu.1],hu.2⟩
  obtain ⟨y,Y,JY⟩:=AdS5CFT4.Gauge.CompactLinear.open_linear_exists C (B R0) (f r0)
  have EQ:=AdS5CFT4.Gauge.CompactLinear.open_linear_unique (C.mono B) R0 y f (fun u hu=>JY u (B hu)) F Y
  have L:Tendsto (fun u:ℝ=>1-u) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have D:Continuous (fun u:ℝ=>1-u):=by fun_prop
    simpa only [sub_self] using D.continuousAt (x:=(1:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  have T:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (holoHorSeed VK Q h c)):=by simpa only [Function.comp_def,V0] using VA.continuousAt.tendsto.comp L
  refine ⟨⟨y,JY,?_⟩⟩
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsLT (show 1-d<1 by linarith)] with u hu
  exact (EQ hu).symm
theorem actual_holo_global_ingoing_nonnegative(VK:V⊆K)(hV:IsOpen V)(Nonneg:∀q:K,0≤(q:ℂ).re){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(c:CVec):Nonempty (HoloIngoing VK Q h c):=actual_holo_global_from_germ VK hV hp qp temp c (actual_holo_hor_germ_nonnegative VK hV Nonneg hp qp temp c)
#print axioms actual_holo_global_ingoing_nonnegative
end AdS5CFT4.Gauge.STUOpticalAll
