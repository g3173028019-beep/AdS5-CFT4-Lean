import AdS5CFT4.Gauge.STULongLocalExistence
/-! Actual original positive-T STU coefficients obey every
smoothness requirement in the local ODE existence theorem.
Use a harmless total extension of the Base record outside the
open physical patch; eventual equality makes derivatives local. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
def unitBase:Base:=⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def safeBase(Q:Charge)(M:ℝ)(qp:∀i,0≤Q i)(r:ℝ):Base:=
  if h:0<r∧0<aPoly Q M r then rationalBase Q M r h.1 qp h.2 else unitBase
theorem actual_safe_base(Q:Charge)(M r:ℝ)(qp:∀i,0≤Q i)(rp:0<r)(ap:0<aPoly Q M r):
    safeBase Q M qp r=rationalBase Q M r rp qp ap:=by simp [safeBase,rp,ap]
theorem physical_polynomials_smooth(Q:Charge)(M r:ℝ):
    ContDiffAt ℝ 1 (pPoly Q) r∧ContDiffAt ℝ 1 (aPoly Q M) r∧
    ∀i:N,ContDiffAt ℝ 1 (fun t=>bPoly Q t i) r:=by
  unfold pPoly aPoly bPoly Moduli.STU.P Moduli.STU.D Moduli.STU.B
  refine ⟨?_,?_,?_⟩
  · fun_prop
  · unfold Moduli.STU.P Moduli.STU.B;fun_prop
  · intro i;fun_prop
theorem physical_smooth_data(Q:Charge)(M r:ℝ)(qp:∀i,0≤Q i)(rp:0<r)(ap:0<aPoly Q M r):
    SmoothData (safeBase Q M qp) (physicalBGJet Q M) (actualMatter Q M)
      (matterLogD Q M) (axionLogD Q M) r:=by
  obtain ⟨P0,A0,B0⟩:=physical_polynomials_smooth Q M r
  have Ap:0<aPoly Q M r:=ap
  have Pp:0<pPoly Q r:=Ppos rp qp
  have Bp (i:N):0<bPoly Q r i:=Bpos rp qp i
  have W (i:N):ContDiffAt ℝ 1 (fun t=>w Q t i) r:=(B0 i).inv (Bp i).ne'
  have CS:ContDiffAt ℝ 1 (c Q) r:=((W 0).add (W 1)).add (W 2)
  have R:ContDiffAt ℝ 1 (fun t:ℝ=>t) r:=by fun_prop
  have PD0:ContDiffAt ℝ 1 (PD Q) r:=by unfold PD;fun_prop
  have DD0:ContDiffAt ℝ 1 (DD Q M) r:=by unfold DD;fun_prop
  have DD1:ContDiffAt ℝ 1 (dRat Q M) r:=by
    unfold dRat
    exact ((R.pow 2).mul P0).div A0 ap.ne'
  have near:∀ᶠ t in 𝓝 r,0<t∧0<aPoly Q M t:=
    (eventually_gt_nhds rp).and (A0.continuousAt.eventually (eventually_gt_nhds ap))
  have M_A:(fun t=>(safeBase Q M qp t).A)=ᶠ[𝓝 r] (aPoly Q M):=by
    filter_upwards [near] with t ht
    rw [actual_safe_base Q M t qp ht.1 ht.2];rfl
  have M_C:(fun t=>(safeBase Q M qp t).C)=ᶠ[𝓝 r] (pPoly Q):=by
    filter_upwards [near] with t ht
    rw [actual_safe_base Q M t qp ht.1 ht.2];rfl
  have M_D:(fun t=>(safeBase Q M qp t).D)=ᶠ[𝓝 r] (dRat Q M):=by
    filter_upwards [near] with t ht
    rw [actual_safe_base Q M t qp ht.1 ht.2];rfl
  have aS:ContDiffAt ℝ 1 (fun t=>DD Q M t/aPoly Q M t) r:=DD0.div A0 ap.ne'
  have gS:ContDiffAt ℝ 1 (fun t=>PD Q t/pPoly Q t) r:=PD0.div P0 Pp.ne'
  have alphaEq:(fun t=>radialAlpha (safeBase Q M qp t) (physicalBGJet Q M t))=ᶠ[𝓝 r](fun t=>DD Q M t/aPoly Q M t):=by
    filter_upwards [M_A] with t ht
    change DD Q M t/(safeBase Q M qp t).A=_
    rw [ht]
  have gammaEq:(fun t=>radialGamma (safeBase Q M qp t) (physicalBGJet Q M t))=ᶠ[𝓝 r](fun t=>PD Q t/pPoly Q t):=by
    filter_upwards [M_C] with t ht
    change PD Q t/(safeBase Q M qp t).C=_
    rw [ht]
  have WD0:ContDiffAt ℝ 1 (WD Q) r:=by unfold WD;fun_prop
  have XD0 (i:N):ContDiffAt ℝ 1 (XD Q i) r:=by unfold XD;fun_prop
  have Y0 (i:N):ContDiffAt ℝ 1 (fun t=>yRat Q t i) r:=by
    unfold yRat
    exact contDiffAt_const.div ((B0 i).pow 2) (pow_ne_zero _ (Bp i).ne')
  have U0 (i:N):ContDiffAt ℝ 1 (fun t=>uRat Q t i) r:=by
    unfold uRat
    fun_prop (disch:=exact Pp.ne')
  have LS:ContDiffAt ℝ 1 (matterLogD Q M) r:=by
    unfold matterLogD;exact aS.sub (contDiffAt_const.div R rp.ne')
  have LQ (i:N):ContDiffAt ℝ 1 (axionLogD Q M i) r:=by
    unfold axionLogD
    fun_prop (disch:=exact (Bp i).ne')
  refine ⟨A0.congr_of_eventuallyEq M_A,P0.congr_of_eventuallyEq M_C,DD1.congr_of_eventuallyEq M_D,
    aS.congr_of_eventuallyEq alphaEq,gS.congr_of_eventuallyEq gammaEq,WD0,fun i=>XD0 i,fun _=>contDiffAt_const,?_,?_,LS,LQ⟩
  · intro i
    apply (Y0 i).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds rp] with t ht
    exact (actual_weights_rational Q ht qp i).1
  · intro i
    apply (U0 i).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds rp] with t ht
    exact (actual_weights_rational Q ht qp i).2
#print axioms physical_smooth_data
end AdS5CFT4.Gauge.STULongDual
