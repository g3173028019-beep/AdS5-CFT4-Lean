import AdS5CFT4.Moduli.LocalizedTTBoltTensor
/-! Necessary regular-bolt slope data for the selected static TT row.
The apparent (B−A)/f singularity is handled by a ratio of true
difference quotients. Upper radial derivatives have finite limits as
specified; no analytic continuation or existence theorem inferred. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Filter Set Real
open scoped Topology

theorem zero_ratio_right {H α β:ℝ}{F D:ℝ→ℝ}
    (zF:F H=0)(zD:D H=0)(dF:HasDerivAt F α H)(dD:HasDerivAt D β H)
    (nz:α≠0)(positive:∀u>H,0<F u):
    Tendsto (fun u=>D u/F u) (𝓝[>]H) (𝓝 (β/α)):=by
  have sF:=dF.tendsto_slope.mono_left (nhdsGT_le_nhdsNE H)
  have sD:=dD.tendsto_slope.mono_left (nhdsGT_le_nhdsNE H)
  apply (sD.div sF nz).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu':H<u:=hu
  simp [slope_def_field,zF,zD]
  field_simp [(sub_pos.mpr hu').ne',(positive u hu').ne']

theorem bolt_trace_limit {H:ℝ}{A B C:ℝ→ℝ}
    (a:ContinuousAt A H)(b:ContinuousAt B H)(c:ContinuousAt C H)
    (tr:∀u>H,A u+B u+3*C u=0):
    A H+B H+3*C H=0:=by
  have L:=((a.tendsto.add b.tendsto).add (c.tendsto.const_mul 3)).mono_left
    (nhdsWithin_le_nhds (s:=Ioi H))
  have E:Tendsto (fun u=>A u+B u+3*C u) (𝓝[>]H) (𝓝 (0:ℝ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (tr u hu).symm
  exact tendsto_nhds_unique L E

theorem necessary_bolt_slope {H M:ℝ}(hp:0<H)
    {F Fp Fpp A B C Ap Bp Bpp:ℝ→ℝ}
    (fH:F H=0)(fHpos:0<Fp H)
    (dF:HasDerivAt F (Fp H) H)(dA:HasDerivAt A (Ap H) H)(dB:HasDerivAt B (Bp H) H)
    (cFp:ContinuousAt Fp H)(cFpp:ContinuousAt Fpp H)
    (cC:ContinuousAt C H)(cBp:ContinuousAt Bp H)(cBpp:ContinuousAt Bpp H)
    (positive:∀u>H,0<F u)(equal:A H=B H)
    (tr:∀u>H,A u+B u+3*C u=0)
    (dv:∀u>H,radialTT (F u) (Fp u) u (A u) (B u) (C u) (Bp u)=0)
    (row:∀u>H,-F u*Bpp u-(Fp u+3*F u/u)*Bp u+
      Fp u^2/(2*F u)*(B u-A u)+6*F u/u^2*(B u-C u)+
      Fpp u*A u+3*Fp u/u*C u+M*B u=0):
    Bp H=(Fpp H+M-7*Fp H/H)/(2*Fp H)*B H:=by
  have d0:(fun u=>B u-A u) H=0:=by simp [equal]
  have R:=zero_ratio_right fH d0 dF (dB.sub dA) fHpos.ne' positive
  have pf:=dF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have pfp:=cFp.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have pfpp:=cFpp.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have pa:=dA.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have pb:=dB.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have pc:=cC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have pBp:=cBp.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have pBpp:=cBpp.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have pu:Tendsto (fun u:ℝ=>u) (𝓝[>]H) (𝓝 H):=tendsto_id.mono_left nhdsWithin_le_nhds
  have t3:Tendsto (fun u:ℝ=>3/u) (𝓝[>]H) (𝓝 (3/H)):=tendsto_const_nhds.div pu hp.ne'
  have V:=((pBp.add ((pfp.div_const 2).mul R)).add (t3.mul (pb.sub pc)))
  have V0:Tendsto (fun u=>Bp u+Fp u/2*((B u-A u)/F u)+3/u*(B u-C u))
      (𝓝[>]H) (𝓝 (0:ℝ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have eq:=dv u hu
    unfold radialTT at eq
    rw [←eq]
    ring
  have vEq:=tendsto_nhds_unique V V0
  have T1:=pf.neg.mul pBpp
  have T2:=(pfp.add (((pf.const_mul 3).div pu hp.ne'))).mul pBp
  have T3:=((pfp.pow 2).div_const 2).mul R
  have T4:=(((pf.const_mul 6).div (pu.pow 2) (pow_ne_zero _ hp.ne')).mul (pb.sub pc))
  have T5:=pfpp.mul pa
  have T6:=((pfp.const_mul 3).div pu hp.ne').mul pc
  have T7:=pb.const_mul M
  have Z:=((((((T1.sub T2).add T3).add T4).add T5).add T6).add T7)
  have Z0:Tendsto (fun u=>-F u*Bpp u-(Fp u+3*F u/u)*Bp u+
      Fp u^2/2*((B u-A u)/F u)+6*F u/u^2*(B u-C u)+
      Fpp u*A u+3*Fp u/u*C u+M*B u) (𝓝[>]H) (𝓝 (0:ℝ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [←row u hu]
    ring
  have zEq:=tendsto_nhds_unique Z Z0
  have trH:=bolt_trace_limit dA.continuousAt dB.continuousAt cC tr
  rw [equal] at trH
  have C0:C H= -(2/3)*B H:=by linarith
  rw [C0,fH,equal] at zEq
  rw [C0] at vEq
  simp only [neg_zero,zero_mul,mul_zero,zero_div,zero_add,sub_zero] at zEq
  field_simp [fHpos.ne',hp.ne'] at vEq zEq ⊢
  linear_combination -(1/2)*zEq+(Fp H/2)*vEq

/-- Substitute the actual global Schwarzschild-AdS temperature and
radial lapse jets into the necessary l=1 slope at the bolt. -/
theorem physical_bolt_slope_coefficient {L H:ℝ}(lp:0<L)(hp:0<H):
    (Global.FDD L (Global.mass L H) H+massSquared1 L-
      7*Global.FD L (Global.mass L H) H/H)/(2*Global.FD L (Global.mass L H) H)=
        -(20*L^2+27*H^2)/(4*H*(L^2+2*H^2)):=by
  have p:0<Global.FD L (Global.mass L H) H:=by unfold Global.FD Global.mass;positivity
  have q:0<L^2+2*H^2:=by positivity
  unfold Global.FDD Global.FD Global.mass massSquared1
  field_simp [lp.ne',hp.ne',q.ne']
  <;>ring
#print axioms zero_ratio_right
#print axioms necessary_bolt_slope
#print axioms physical_bolt_slope_coefficient
end AdS5CFT4.Moduli.Localized.GL
