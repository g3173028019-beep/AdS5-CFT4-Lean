import AdS5CFT4.Gauge.STUOpticalAllPhysical
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology BigOperators ComplexConjugate
theorem opt_horizon_profile{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re)(c:CVec):
    ∃f:ℝ→OState,∃d:ℝ,0<d∧d≤1/2∧Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (optHorSeed Q h s c))∧
      ∀u∈Ioo (1-d) 1,HasDerivAt f (optEFOperator Q h s u (f u)) u:=by
  obtain ⟨v,dv,VA,V0,δ,δp,J⟩:=actual_opt_hor_germ hp qp temp hs c
  let d:=min δ (1/2)
  have dp:0<d:=lt_min δp (by norm_num)
  let f:=fun u:ℝ=>v (1-u)
  refine ⟨f,d,dp,min_le_right ..,?_,?_⟩
  · have L:Tendsto (fun u:ℝ=>1-u) (𝓝[<] (1:ℝ)) (𝓝 0):=by
      have H:Continuous (fun u:ℝ=>1-u):=continuous_const.sub continuous_id
      simpa only [sub_self] using H.continuousAt (x:=(1:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    have T:=VA.continuousAt.tendsto.comp L
    simpa only [Function.comp_def,V0] using T
  · intro u hu
    have xp:0<1-u:=sub_pos.mpr hu.2
    have X:‖1-u‖<δ:=by rw [Real.norm_eq_abs,abs_of_pos xp];exact (show 1-u<d by linarith [hu.1]).trans_le (min_le_left ..)
    have E:=J (1-u) X
    have F:HasDerivAt f ((-1:ℝ) • dv (1-u)) u:=E.1.scomp u ((hasDerivAt_id' u).const_sub 1)
    apply F.congr_deriv
    have A:=congrArg (fun w:OState=>(1-u)⁻¹ • w) E.2
    rw [smul_smul,inv_mul_cancel₀ xp.ne',one_smul] at A
    rw [A]
    change (-1:ℝ) • ((1-u)⁻¹ • optHorOp Q h s (1-u) (v (1-u)))=_
    unfold optHorOp optEFOperator
    rw [show 1-(1-u)=u by ring,smul_smul,neg_one_mul]
    rfl
structure Ingoing(Q:Charge)(h:ℝ)(s:ℂ)(c:CVec) where
  state:ℝ→OState
  evolution:∀u∈exterior,HasDerivAt state (optEFOperator Q h s u (state u)) u
  horizon:Tendsto state (𝓝[<] (1:ℝ)) (𝓝 (optHorSeed Q h s c))
theorem actual_optical_global_ingoing{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re)(c:CVec):Nonempty (Ingoing Q h s c):=by
  obtain ⟨f,d,dp,d1,FT,F⟩:=opt_horizon_profile hp qp temp hs c
  let A:ℝ→OState→L[ℝ]OState:=fun u=>(optEFOperator Q h s u).restrictScalars ℝ
  have C:ContinuousOn A exterior:=(ContinuousLinearMap.continuous_restrictScalars ℝ : Continuous (fun M:End OState=>M.restrictScalars ℝ)).comp_continuousOn (opt_ef_cont hp qp temp s)
  let r0:=1-d/2
  have R0:r0∈Ioo (1-d) 1:=⟨by unfold r0;linarith,by unfold r0;linarith⟩
  have B:Ioo (1-d) 1⊆exterior:=fun u hu=>⟨by linarith [hu.1],hu.2⟩
  obtain ⟨y,Y,J⟩:=AdS5CFT4.Gauge.CompactLinear.open_linear_exists C (B R0) (f r0)
  have EQ:EqOn y f (Ioo (1-d) 1):=
    AdS5CFT4.Gauge.CompactLinear.open_linear_unique (C.mono B) R0 y f (fun u hu=>J u (B hu)) F Y
  have T:Tendsto y (𝓝[<] (1:ℝ)) (𝓝 (optHorSeed Q h s c)):=by
    apply FT.congr'
    filter_upwards [Ioo_mem_nhdsLT (show 1-d<1 by linarith)] with u hu
    exact (EQ hu).symm
  exact ⟨⟨y,J,T⟩⟩
def ingoingEF{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):EFMode Q h s:=
  actual_optical_EFMode hp qp temp s U.state U.evolution
theorem ingoing_horizon_a{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(i:Fin 3):
    Tendsto (fun u=>(ingoingEF U hp qp temp).a u i) (𝓝[<] (1:ℝ)) (𝓝 (c i)):=by
  have H:Continuous (fun v:OState=>v.1 i):=(continuous_apply i).comp continuous_fst
  exact H.continuousAt.tendsto.comp U.horizon
theorem ingoing_horizon_momentum{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(i:Fin 3):
    Tendsto (fun u=>efMomentum Q h s (ingoingEF U hp qp temp).a (ingoingEF U hp qp temp).da u i)
      (𝓝[<] (1:ℝ)) (𝓝 (-s*(α Q h 1 i:ℂ)*c i)):=by
  have H:Continuous (fun v:OState=>v.2 i):=(continuous_apply i).comp continuous_snd
  have T:=H.continuousAt.tendsto.comp U.horizon
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with u hu
  exact (opt_momentum_read hp qp temp hu s (U.state u) i).symm
theorem opt_work_tendsto_zero{Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(F:Filter ℝ)(b:CVec)
    (A:∀i:Fin 3,Tendsto (fun u=>m.U u i) F (𝓝 0))
    (B:∀i:Fin 3,Tendsto (fun u=>m.J u i) F (𝓝 (b i))):Tendsto (workC m) F (𝓝 0):=by
  have C (i:Fin 3):Tendsto (fun u=>conj (m.U u i)*m.J u i) F (𝓝 0):=by
    simpa only [map_zero,zero_mul,Function.comp_apply] using (Complex.continuous_conj.continuousAt.tendsto.comp (A i)).mul (B i)
  have E:=((C 0).add (C 1)).add (C 2)
  simp only [add_zero] at E
  apply E.congr
  intro y;unfold workC;norm_num [Fin.sum_univ_three]
theorem ingoing_optical_work{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re):
    Tendsto (workC (canonical (ingoingEF U hp qp temp) hp qp temp)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have L:=multiplier_decay hp qp temp hs
  let m:=ingoingEF U hp qp temp
  let v:=canonical m hp qp temp
  change Tendsto (workC v) _ _
  apply opt_work_tendsto_zero v _ (0:CVec)
  · intro i
    change Tendsto (fun u=>multiplier Q h s u*m.a u i) _ _
    simpa only [zero_mul] using L.mul (ingoing_horizon_a U hp qp temp i)
  · intro i
    change Tendsto (fun u=>multiplier Q h s u*efMomentum Q h s m.a m.da u i) _ (𝓝 (0:ℂ))
    simpa only [zero_mul] using L.mul (ingoing_horizon_momentum U hp qp temp i)
#print axioms actual_optical_global_ingoing
#print axioms ingoing_optical_work
end AdS5CFT4.Gauge.STUOpticalAll
