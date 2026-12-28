import AdS5CFT4.Gauge.AxionPlasmaGeometry
/-! Exact nonlinear conditional warp relation and signed dilaton on
the selected regular homogeneous axion plasma. The scalar flux and
the actual longitudinal-minus-transverse Einstein source cancel.
This proves the MT shape H=exp(−φ) from local equations plus regular
horizon and isotropic UV normalization, without assuming a global
nonlinear solution exists. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Set Filter AdS5CFT4.Gauge.MagneticHot
open scoped Topology ContDiff
def geometricAnis(m:Warp)(r:ℝ):ℝ:=volume4 m r*(lnD m.z r-lnD m.w r)
theorem actual_anis_eq {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r):
    anis m r=geometricAnis m r:=by
  obtain ⟨n,z,w⟩:=reg.positive r rp
  simp only [anis,geometricAnis,volume4,lnD]
  field_simp [n.ne',z.ne',w.ne']
theorem actual_anis_jet {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(rp:0<r):
    HasDerivAt (anis m) (-(volume4 m r)*axMass m φ a r/2) r:=by
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  obtain ⟨N,Z,W,_⟩:=h.reg.jets r rp
  have D:=((actual_volume_jet h.reg rp).mul ((dj z Z).hasDerivAt.sub (dj w W).hasDerivAt))
  apply (D.congr_deriv ?_).congr_of_eventuallyEq
  · exact (eventually_gt_nhds rp).mono (fun t ht=>actual_anis_eq h.reg ht)
  · change volume4 m r*theta m r*(lnD m.z r-lnD m.w r)+
      volume4 m r*(deriv (lnD m.z) r-deriv (lnD m.w) r)=_
    rw [actual_spatial_Einstein_difference h rp];ring
def combine(m:Warp)(φ:ℝ→ℝ)(r:ℝ):ℝ:=2*anis m r+dilFlux m φ r
theorem combined_jet {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(rp:0<r):
    HasDerivAt (combine m φ) 0 r:=by
  apply (((actual_anis_jet h rp).const_mul 2).fun_add (h.dilaton r rp)).congr_deriv
  ring
structure Boundary (m:Warp)(φ:ℝ→ℝ):Prop where
  horizon:Horizon m
  scalarHorizon:ContDiffAt ℝ 1 φ 0
  dilUV:Tendsto φ atTop (𝓝 0)
  shapeUV:Tendsto (fun r=>m.z r/m.w r) atTop (𝓝 1)
theorem flux_at_horizon {m:Warp}{φ:ℝ→ℝ}(h:Boundary m φ):
    ContinuousAt (dilFlux m φ) 0 ∧ dilFlux m φ 0=0 ∧
    ContinuousAt (combine m φ) 0 ∧ combine m φ 0=0:=by
  obtain ⟨N,Z,W⟩:=h.horizon.regular
  have Q:ContDiffAt ℝ 0 (deriv φ) 0:=(h.scalarHorizon.fderiv_right (by decide)).clm_apply (g:=fun _ => (1:ℝ)) contDiffAt_const
  have P:ContinuousAt (deriv φ) 0:=Q.continuousAt
  have V:ContinuousAt (volume4 m) 0:= (N.continuousAt.mul Z.continuousAt).mul (W.continuousAt.pow 2)
  have D:ContinuousAt (dilFlux m φ) 0:=V.mul P
  have A:ContinuousAt (anis m) 0:=(horizon_continuity h.horizon).2
  exact ⟨D,by simp [dilFlux,volume4,h.horizon.zero],(A.const_mul 2).add D,by simp [combine,anis,dilFlux,volume4,h.horizon.zero]⟩
theorem combined_zero {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(rp:0<r):
    combine m φ r=0:=by
  have C {s t:ℝ}(sp:0<s)(tp:0<t):combine m φ s=combine m φ t:=
    isOpen_Ioi.is_const_of_deriv_eq_zero (s:=Ioi 0) isPreconnected_Ioi
      (fun y hy=>(combined_jet h hy).differentiableAt.differentiableWithinAt)
      (fun y hy=>(combined_jet h hy).deriv) sp tp
  have T:Tendsto (combine m φ) (𝓝[>] 0) (𝓝 (combine m φ r)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (C ht rp).symm
  exact (tendsto_nhds_unique T ((flux_at_horizon b).2.2.1.tendsto.mono_left nhdsWithin_le_nhds)).trans (flux_at_horizon b).2.2.2
def logShape(m:Warp)(φ:ℝ→ℝ)(r:ℝ):ℝ:=log (m.z r/m.w r)+φ r/2
theorem true_shape_jet {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r):
    HasDerivAt (logShape m φ) (lnD m.z r-lnD m.w r+deriv φ r/2) r:=by
  obtain ⟨n,z,w⟩:=reg.positive r rp
  obtain ⟨N,Z,W,F⟩:=reg.jets r rp
  have A:=((jet z Z).div (jet w W) w.ne')
  have P:=((Real.hasDerivAt_log (div_pos z w).ne').comp r A).fun_add ((F.differentiableAt (by decide)).hasDerivAt.div_const 2)
  apply P.congr_deriv
  field_simp [z.ne',w.ne']
theorem warp_log_zero {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(rp:0<r):
    logShape m φ r=0:=by
  have D {s:ℝ}(sp:0<s):HasDerivAt (logShape m φ) 0 s:=by
    have C:=combined_zero h b sp
    rw [combine,actual_anis_eq h.reg sp,geometricAnis,dilFlux] at C
    obtain ⟨n,z,w⟩:=h.reg.positive s sp
    have P:0<volume4 m s:=by unfold volume4;positivity
    have Q:lnD m.z s-lnD m.w s+deriv φ s/2=0:=by
      apply mul_left_cancel₀ P.ne'
      linear_combination C/2
    simpa [Q] using true_shape_jet h.reg sp
  have C {s t:ℝ}(sp:0<s)(tp:0<t):logShape m φ s=logShape m φ t:=
    isOpen_Ioi.is_const_of_deriv_eq_zero (s:=Ioi 0) isPreconnected_Ioi
      (fun y hy=>(D hy).differentiableAt.differentiableWithinAt)
      (fun y hy=>(D hy).deriv) sp tp
  have U:Tendsto (logShape m φ) atTop (𝓝 0):=by
    have H:ContinuousAt log 1:=continuousAt_log (by norm_num)
    change Tendsto (fun r=>log (m.z r/m.w r)+φ r/2) atTop (𝓝 0)
    simpa using (H.tendsto.comp b.shapeUV).add (b.dilUV.div_const 2)
  have T:Tendsto (logShape m φ) atTop (𝓝 (logShape m φ r)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s sp
    exact (C sp rp).symm
  exact tendsto_nhds_unique T U
theorem exact_warp_ratio {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(rp:0<r):
    (m.w r/m.z r)^2=exp (φ r):=by
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  have E:=warp_log_zero h b rp
  unfold logShape at E
  have R:log (m.z r/m.w r)= -φ r/2:=by linarith
  have T:m.z r/m.w r=exp (-φ r/2):=by rw [←R,exp_log (div_pos z w)]
  have Q:m.w r/m.z r=exp (φ r/2):=by
    have U:=congrArg (fun x:ℝ=>x⁻¹) T
    simpa [inv_div,←exp_neg,neg_div] using U
  rw [Q,pow_two,←exp_add]
  congr 1;ring
theorem exact_horizon_ratio {L a:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ):
    (m.w 0/m.z 0)^2=exp (φ 0):=by
  have P:ContinuousAt (fun r=>(m.w r/m.z r)^2) 0:=
    ((b.horizon.regular.2.2.continuousAt).div b.horizon.regular.2.1.continuousAt b.horizon.positive.1.ne').pow 2
  have Q:ContinuousAt (fun r=>exp (φ r)) 0:=by
    exact Real.continuous_exp.continuousAt.comp b.scalarHorizon.continuousAt
  have E:(fun r=>(m.w r/m.z r)^2)=ᶠ[𝓝[>] 0](fun r=>exp (φ r)):=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact exact_warp_ratio h b hr
  exact tendsto_nhds_unique (P.tendsto.mono_left nhdsWithin_le_nhds) ((Q.tendsto.mono_left nhdsWithin_le_nhds).congr' E.symm)
#print axioms combined_zero
#print axioms warp_log_zero
#print axioms exact_horizon_ratio
end AdS5CFT4.Gauge.AxionPlasma
