import AdS5CFT4.Gauge.STULongFuchsAnalyticBG
import AdS5CFT4.Gauge.STULongBackgroundScalar
/-! Genuine regular horizon limits of the original background
matter equations. They are essential: without these identities
the regular EF metric source need not satisfy the horizon
compatibility relation. No division by vanishing blackening
factor at the horizon is made. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Set Filter AdS5CFT4.Moduli.STU
open scoped BigOperators Topology
def horBgBForce(J:HorCoeff):ℂ:=∑i:N,(J.U0 i/3-J.Y0 i*(J.q i)^2/(6*J.C))
def horBgXForce(J:HorCoeff)(i:N):ℂ:=projectC (fun j=>J.U0 j+J.Y0 j*(J.q j)^2/J.C) i
theorem actual_bforce_ext{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    let J:=physicalHor Q h r
    ((r-h:ℝ):ℂ)*(WDD Q r:ℂ)+J.ell*J.Bp=J.D*horBgBForce J:=by
  dsimp only
  rw [←actual_hor_bg hp hr qp temp]
  have rp:=hp.trans hr
  have ap:=physical_ap hp hr qp temp
  let M:=horizonM Q h
  have E:=true_reduced_Bbg_eq (Q:=Q) (M:=M) rp qp ap (horizonM_pos hp qp).le
  rw [true_Bbg_lap rp qp ap] at E
  have H: matterKernel Q M r/rhoRat Q r=1/dRat Q M r:=by
    unfold matterKernel rhoRat dRat
    field_simp [rp.ne',ap.ne',(Ppos rp qp).ne'] <;>ring
  rw [H] at E
  have D0:0<dRat Q M r:=by unfold dRat;positivity [Ppos rp qp]
  have EE:WDD Q r+matterLogD Q M r*WD Q r=
      dRat Q M r*(totalU (actualMatter Q M r)/3-axionChargeSquare (actualMatter Q M r)/(3*pPoly Q r)):=by
    field_simp [D0.ne'] at E
    linear_combination E/3
  norm_num [horFromStatic,horBgBForce,rationalBase,actualMatter,totalU,axionChargeSquare,Fin.sum_univ_three] at ⊢
  push_cast
  have Z:=congrArg Complex.ofReal EE
  dsimp [M] at Z
  norm_num [totalU,axionChargeSquare,actualMatter,Fin.sum_univ_three] at Z
  push_cast at Z
  linear_combination ((r:ℂ)-(h:ℂ))*Z
theorem actual_xforce_ext{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(i:N):
    let J:=physicalHor Q h r
    ((r-h:ℝ):ℂ)*(XDD Q i r:ℂ)+J.ell*J.xp i=J.D*horBgXForce J i:=by
  dsimp only
  rw [←actual_hor_bg hp hr qp temp]
  have rp:=hp.trans hr
  have ap:=physical_ap hp hr qp temp
  let M:=horizonM Q h
  have E:=actual_reduced_Xbg_eq (Q:=Q) (M:=M) rp qp ap (horizonM_pos hp qp).le i
  rw [true_Xbg_lap rp qp ap i] at E
  have H: matterKernel Q M r/rhoRat Q r=1/dRat Q M r:=by
    unfold matterKernel rhoRat dRat
    field_simp [rp.ne',ap.ne',(Ppos rp qp).ne'] <;>ring
  rw [H] at E
  have D0:0<dRat Q M r:=by unfold dRat;positivity [Ppos rp qp]
  have EE:XDD Q i r+matterLogD Q M r*XD Q i r=
      dRat Q M r*(physSigForce Q M r i-(∑j:N,physSigForce Q M r j)/3):=by
    field_simp [D0.ne'] at E
    linear_combination E/3
  norm_num [horFromStatic,horBgXForce,rationalBase,actualMatter,projectC,Fin.sum_univ_three] at ⊢
  push_cast
  have Z:=congrArg Complex.ofReal EE
  dsimp [M] at Z
  norm_num [physSigForce,actualMatter,Fin.sum_univ_three] at Z
  push_cast at Z
  linear_combination ((r:ℂ)-(h:ℂ))*Z
theorem hor_bg_force_analytic{J:ℝ→HorCoeff}{h:ℝ}(H:HorAnalytic J h)(nc:(J h).C≠0):
    AnalyticAt ℝ (fun r=>horBgBForce (J r)) h∧
      ∀i:N,AnalyticAt ℝ (fun r=>horBgXForce (J r) i) h:=by
  have U(i:N):=H.U0 i;have Y(i:N):=H.Y0 i;have q(i:N):=H.q i;have C:=H.C
  have C6:6*(J h).C≠0:=mul_ne_zero (by norm_num) nc
  refine ⟨?_,?_⟩
  · unfold horBgBForce;fun_prop (disch:=assumption)
  · intro i;unfold horBgXForce projectC;fun_prop (disch:=assumption)
theorem regular_force_limit(h:ℝ)(S E B D F:ℝ→ℂ)
    (CS:ContinuousAt S h)(CE:ContinuousAt E h)(CB:ContinuousAt B h)
    (CD:ContinuousAt D h)(CF:ContinuousAt F h)(E0:E h=1)
    (H:∀r:ℝ,h<r→((r-h:ℝ):ℂ)*S r+E r*B r=D r*F r):
    B h=D h*F h:=by
  have X:ContinuousAt (fun r:ℝ=>((r-h:ℝ):ℂ)) h:=Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  have C0:ContinuousAt (fun r=>((r-h:ℝ):ℂ)*S r+E r*B r) h:=(X.mul CS).add (CE.mul CB)
  have C1:ContinuousAt (fun r=>D r*F r) h:=CD.mul CF
  have N:∀ᶠ r in 𝓝[>] h,((r-h:ℝ):ℂ)*S r+E r*B r=D r*F r:=by
    filter_upwards [self_mem_nhdsWithin] with r hr;exact H r hr
  have Z:=tendsto_nhds_unique_of_eventuallyEq C0.continuousWithinAt C1.continuousWithinAt N
  simpa [E0] using Z
theorem actual_WDD_cont{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):ContinuousAt (fun r=>(WDD Q r:ℂ)) h:=by
  have b0(i:N):Moduli.STU.B Q h i≠0:=(Bpos hp qp i).ne'
  have B(i:N):ContinuousAt (fun r=>Moduli.STU.B Q r i) h:=by unfold Moduli.STU.B;fun_prop
  have W(i:N):ContinuousAt (fun r=>w Q r i) h:=(B i).inv₀ (b0 i)
  unfold WDD c c2
  fun_prop (disch:=norm_num)
theorem actual_XDD_cont{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:N):ContinuousAt (fun r=>(XDD Q i r:ℂ)) h:=by
  have b0(j:N):Moduli.STU.B Q h j≠0:=(Bpos hp qp j).ne'
  have B(j:N):ContinuousAt (fun r=>Moduli.STU.B Q r j) h:=by unfold Moduli.STU.B;fun_prop
  have W(j:N):ContinuousAt (fun r=>w Q r j) h:=(B j).inv₀ (b0 j)
  have C:ContinuousAt (c Q) h:=((W 0).add (W 1)).add (W 2)
  have C2:ContinuousAt (c2 Q) h:=(((W 0).pow 2).add ((W 1).pow 2)).add ((W 2).pow 2)
  have R:ContinuousAt (fun r:ℝ=>r) h:=continuousAt_id
  have Z:ContinuousAt (XDD Q i) h:=
    (((C.div_const 3).sub (W i)).const_mul 2).add
      ((((R.pow 2).const_mul 4)).mul (((W i).pow 2).sub (C2.div_const 3)))
  exact Complex.continuous_ofReal.continuousAt.comp Z
theorem horizon_bg_b{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    (physicalHor Q h h).Bp=(physicalHor Q h h).D*horBgBForce (physicalHor Q h h):=by
  let J:=physicalHor Q h
  have H:HorAnalytic J h:=actual_hor_analytic hp qp temp
  have BF:=hor_bg_force_analytic H (ofReal_ne_zero.mpr (Ppos hp qp).ne')
  have EE: (J h).ell=1:=(horizon_coefficients hp qp temp 0).2.1
  apply regular_force_limit h (fun r=>(WDD Q r:ℂ)) (fun r=>(J r).ell) (fun r=>(J r).Bp) (fun r=>(J r).D)
    (fun r=>horBgBForce (J r)) (actual_WDD_cont hp qp) H.ell.continuousAt H.Bp.continuousAt H.D.continuousAt BF.1.continuousAt EE
  exact fun r hr=>actual_bforce_ext hp hr qp temp
theorem horizon_bg_x{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(i:N):
    (physicalHor Q h h).xp i=(physicalHor Q h h).D*horBgXForce (physicalHor Q h h) i:=by
  let J:=physicalHor Q h
  have H:HorAnalytic J h:=actual_hor_analytic hp qp temp
  have BF:=hor_bg_force_analytic H (ofReal_ne_zero.mpr (Ppos hp qp).ne')
  have EE:(J h).ell=1:=(horizon_coefficients hp qp temp 0).2.1
  apply regular_force_limit h (fun r=>(XDD Q i r:ℂ)) (fun r=>(J r).ell) (fun r=>(J r).xp i) (fun r=>(J r).D)
    (fun r=>horBgXForce (J r) i) (actual_XDD_cont hp qp i) H.ell.continuousAt (H.xp i).continuousAt H.D.continuousAt (BF.2 i).continuousAt EE
  exact fun r hr=>actual_xforce_ext hp hr qp temp i
theorem horizon_bg_forces{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    let J:=physicalHor Q h h
    J.Bp=J.D*horBgBForce J∧∀i:N,J.xp i=J.D*horBgXForce J i:=
  ⟨horizon_bg_b hp qp temp,horizon_bg_x hp qp temp⟩
#print axioms actual_bforce_ext
#print axioms actual_xforce_ext
#print axioms horizon_bg_forces
end AdS5CFT4.Gauge.STULongDual
