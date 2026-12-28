import AdS5CFT4.Gauge.AxionHeatBackground
/-! Selected DC thermal source in original longitudinal axion
channel. Write B_t=H(r)−ζ t C(r), C=n²/z², B_r=B(r),
ψ=ψ(r). The source carries an explicit time derivative, so
the radial constraint is not a static zero-mode guess. Actual
Euler equations for the KK vector/axion density provide both
the source force and conserved radial heat Wronskian. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionHeat
open Real Set Filter AdS5CFT4.Gauge.MagneticHot
open AdS5CFT4.Gauge.AxionPlasma (OnShell Regular)
open scoped Topology

def drivenT(m:Warp)(H:ℝ→ℝ)(ζ r t:ℝ):ℝ:=H r-ζ*t*redshift m r
def rtField(m:Warp)(Hd:ℝ→ℝ)(ζ r t:ℝ):ℝ:=Hd r-ζ*t*redshiftD m r
def Jradial(m:Warp)(φ B dψ:ℝ→ℝ)(a r:ℝ):ℝ:=Y m φ r*(dψ r-a*B r)
def Jtime(m:Warp)(φ H:ℝ→ℝ)(a ζ r t:ℝ):ℝ:=
  a*Y m φ r*drivenT m H ζ r t/(m.n r)^2

theorem actual_time_source(m:Warp)(H:ℝ→ℝ)(ζ r t:ℝ):
    HasDerivAt (drivenT m H ζ r) (-ζ*redshift m r) t:=by
  unfold drivenT
  convert (((hasDerivAt_id t).const_mul (ζ*redshift m r)).const_sub (H r)) using 1
  · funext y;simp only [id_eq];ring
  · norm_num <;>ring

theorem actual_radial_source {m:Warp}{φ H:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)
    (Hd ζ t:ℝ)(J:HasDerivAt H Hd r):
    HasDerivAt (fun r=>drivenT m H ζ r t) (Hd-ζ*t*redshiftD m r) r:=by
  unfold drivenT
  exact J.fun_sub ((redshift_jet reg rp).const_mul (ζ*t))

theorem actual_radial_force_jet(m:Warp)(Hd:ℝ→ℝ)(ζ r t:ℝ):
    HasDerivAt (fun t=>K m r*rtField m Hd ζ r t) (-ζ*K m r*redshiftD m r) t:=by
  unfold rtField
  convert ((((hasDerivAt_id t).const_mul (ζ*redshiftD m r)).const_sub (Hd r)).const_mul (K m r)) using 1
  · funext y;simp only [id_eq];ring
  · norm_num <;>ring

/-- The original gauge equations at t=0, obtained by varying B_r
and B_t in the actual quadratic action. The physical background
has no R electric charge. Existence of a full perturbed solution
with the UV and ingoing conditions remains a separate BVP. -/
structure LinearRows(m:Warp)(φ H Hd B dψ:ℝ→ℝ)(a ζ:ℝ):Prop where
  actualH:∀r:ℝ,0<r→HasDerivAt H (Hd r) r
  temporal:∀r:ℝ,0<r→HasDerivAt (fun r=>K m r*Hd r) (a*Jtime m φ H a ζ r 0) r
  radial:∀r:ℝ,0<r→HasDerivAt (fun t=>K m r*rtField m Hd ζ r t) (-a*Jradial m φ B dψ a r) 0

theorem actual_force_constraint {m:Warp}{φ H Hd B dψ:ℝ→ℝ}{a ζ r:ℝ}
    (reg:Regular m φ)(hr:0<r)(h:LinearRows m φ H Hd B dψ a ζ):
    a*Jradial m φ B dψ a r=ζ*sourceFlux m r:=by
  have E: -ζ*K m r*redshiftD m r= -a*Jradial m φ B dψ a r:=
    (actual_radial_force_jet m Hd ζ r 0).unique (h.radial r hr)
  have F:=actual_KC reg hr
  linear_combination E+ζ*F

def heatCurrent(m:Warp)(H Hd:ℝ→ℝ)(r:ℝ):ℝ:=
  redshift m r*(K m r*Hd r)-H r*sourceFlux m r

theorem actual_heat_current_jet {L a ζ r:ℝ}{m:Warp}{φ H Hd B dψ:ℝ→ℝ}
    (bg:OnShell L m φ a)(h:LinearRows m φ H Hd B dψ a ζ)(hr:0<r):
    HasDerivAt (heatCurrent m H Hd) 0 r:=by
  unfold heatCurrent
  apply (((redshift_jet bg.reg hr).mul (h.temporal r hr)).fun_sub
    ((h.actualH r hr).mul (actual_sourceFlux_jet bg hr))).congr_deriv
  unfold Jtime drivenT
  simp only [mul_zero,zero_mul,sub_zero]
  have F:=actual_KC bg.reg hr
  rw [←F]
  unfold redshift
  field_simp [(bg.reg.positive r hr).1.ne',(bg.reg.positive r hr).2.1.ne'] <;>ring

theorem heat_current_radially_conserved {L a ζ:ℝ}{m:Warp}{φ H Hd B dψ:ℝ→ℝ}
    (bg:OnShell L m φ a)(h:LinearRows m φ H Hd B dψ a ζ)
    {r s:ℝ}(rp:0<r)(sp:0<s):
    heatCurrent m H Hd r=heatCurrent m H Hd s:=
  isOpen_Ioi.is_const_of_deriv_eq_zero (s:=Ioi 0) isPreconnected_Ioi
    (fun t ht=>(actual_heat_current_jet bg h ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(actual_heat_current_jet bg h ht).deriv) rp sp

/-- In ingoing proper-radial coordinates the original metric
one-form has B_r^EF=B_r−B_t/n. The three weighted limits below
are the controlled ingoing conditions needed for the DC readout,
including a finite horizon value H0 of B_t at t=0. -/
structure Ingoing(m:Warp)(H Hd B dψ:ℝ→ℝ)(H0:ℝ):Prop where
  Hlimit:Tendsto H (𝓝[>] (0:ℝ)) (𝓝 H0)
  Hdlimit:Tendsto (fun r=>m.n r*Hd r) (𝓝[>] (0:ℝ)) (𝓝 0)
  Blimit:Tendsto (fun r=>m.n r*B r) (𝓝[>] (0:ℝ)) (𝓝 H0)
  axlimit:Tendsto (fun r=>m.n r*dψ r) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem actual_horizon_force {m:Warp}{φ H Hd B dψ:ℝ→ℝ}{L a ζ H0:ℝ}
    (bg:OnShell L m φ a)(hor:Horizon m)(pc:ContinuousAt φ 0)
    (li:LinearRows m φ H Hd B dψ a ζ)(inG:Ingoing m H Hd B dψ H0):
    -(a^2*exp (2*φ 0))*H0=2*kappaH m*ζ:=by
  have A:Tendsto (fun r=>m.z r*(m.w r)^2*exp (2*φ r))
      (𝓝[>] (0:ℝ)) (𝓝 (areaH m*exp (2*φ 0))) :=
    (((hor.regular.2.1.continuousAt.mul (hor.regular.2.2.continuousAt.pow 2)).mul
      (Real.continuous_exp.continuousAt.comp (pc.const_mul 2))).tendsto.mono_left nhdsWithin_le_nhds)
  have B0:=inG.axlimit.sub (inG.Blimit.const_mul a)
  have B1:Tendsto (fun r=>a*Jradial m φ B dψ a r) (𝓝[>] (0:ℝ))
      (𝓝 (a*(areaH m*exp (2*φ 0))*(0-a*H0))) :=by
    apply ((A.const_mul a).mul B0).congr'
    filter_upwards with r
    unfold Jradial Y Ypoint;ring
  have S:=((sourceFlux_horizon hor).1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).const_mul ζ
  have S0:Tendsto (fun r=>a*Jradial m φ B dψ a r) (𝓝[>] (0:ℝ)) (𝓝 (ζ*(sourceFlux m 0))):=by
    apply S.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (actual_force_constraint bg.reg hr li).symm
  have E:=tendsto_nhds_unique B1 S0
  rw [(sourceFlux_horizon hor).2] at E
  have P:0<areaH m:=by unfold areaH;positivity [hor.positive.1,hor.positive.2.1]
  apply mul_left_cancel₀ P.ne'
  linear_combination E

theorem actual_heat_horizon_limit {m:Warp}{φ H Hd B dψ:ℝ→ℝ}{H0:ℝ}
    (reg:Regular m φ)(hor:Horizon m)(inG:Ingoing m H Hd B dψ H0):
    Tendsto (heatCurrent m H Hd) (𝓝[>] (0:ℝ)) (𝓝 (-(2*kappaH m*areaH m)*H0)):=by
  have A:ContinuousAt (fun r=>m.z r*(m.w r)^2) 0:=hor.regular.2.1.continuousAt.mul (hor.regular.2.2.continuousAt.pow 2)
  have T:=((A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).mul inG.Hdlimit)
  have S:=inG.Hlimit.mul ((sourceFlux_horizon hor).1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have V:=T.sub S
  rw [(sourceFlux_horizon hor).2, mul_zero,zero_sub, mul_comm H0] at V
  rw [neg_mul]
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr:0<r)
  obtain ⟨N,Z,W⟩:=reg.positive r hr
  unfold heatCurrent redshift K Kpoint
  field_simp [N.ne',Z.ne'] <;>ring

/-- The raw Komar/Wronskian heat flux, divided by 16πG5,
has physical DC conductivity 4π s T/(a² exp(2φ_h)).
Boundary identification of Komar heat with the renormalized
transport current and absence of other sources are explicit
readout inputs, not a BVP construction. -/
def thermalT(m:Warp):ℝ:=kappaH m/(2*π)
def entropyH(m:Warp)(G:ℝ):ℝ:=areaH m/(4*G)
def kappaDC(m:Warp)(φ:ℝ→ℝ)(a G:ℝ):ℝ:=
  4*π*entropyH m G*thermalT m/(a^2*exp (2*φ 0))

theorem actual_DC_heat {L a ζ H0 G r:ℝ}{m:Warp}{φ H Hd B dψ:ℝ→ℝ}
    (bg:OnShell L m φ a)(hor:Horizon m)(pc:ContinuousAt φ 0)
    (li:LinearRows m φ H Hd B dψ a ζ)(inG:Ingoing m H Hd B dψ H0)
    (an:a≠0)(Gp:0<G)(rp:0<r):
    heatCurrent m H Hd r/(16*π*G)=kappaDC m φ a G*thermalT m*ζ:=by
  have A:=actual_horizon_force bg hor pc li inG
  have B0:=actual_heat_horizon_limit bg.reg hor inG
  have C:Tendsto (heatCurrent m H Hd) (𝓝[>] (0:ℝ)) (𝓝 (heatCurrent m H Hd r)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t tp
    exact heat_current_radially_conserved bg li rp tp
  have E:=tendsto_nhds_unique C B0
  have Hsol:-H0=2*kappaH m*ζ/(a^2*exp (2*φ 0)):=by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ an) (exp_pos (2*φ 0)).ne')).mpr
    linear_combination A
  rw [E,show -(2*kappaH m*areaH m)*H0=(2*kappaH m*areaH m)*(-H0) by ring,Hsol]
  unfold kappaDC thermalT entropyH
  field_simp [an,(exp_pos (2*φ 0)).ne',Gp.ne',pi_ne_zero] <;>ring

#print axioms actual_force_constraint
#print axioms actual_heat_current_jet
#print axioms actual_horizon_force
#print axioms actual_DC_heat
end AdS5CFT4.Gauge.AxionHeat
