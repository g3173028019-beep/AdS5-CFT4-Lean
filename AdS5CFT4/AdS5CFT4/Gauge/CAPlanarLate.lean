import AdS5CFT4.Gauge.CAPlanarBulk
import AdS5CFT4.Gauge.CAPlanarMeeting
import AdS5CFT4.Gauge.CAPlanarCounterterm
import AdS5CFT4.Gauge.CAPlanarSurface
import AdS5CFT4.Moduli.D3BlackStress
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-! Late WDW rate and independent Brown--York boundary energy.
The CA identification C=I/π is a physical conjecture, not a claim
to define circuit complexity. Boundary units and counterterm length
are fixed. The sign of the known late-time correction is retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real Filter Set
open AdS5CFT4.Moduli.Black
open scoped Topology
def energyDensity(L H G:ℝ):ℝ:=3*H^4/(16*π*G*L^5)
def bulkRate (L H G r:ℝ):ℝ:= -r^4/(8*π*G*L^5)
def actionRate (L H G α ℓ r:ℝ):ℝ:=bulkRate L H G r+H^4/(4*π*G*L^5)+
  jointRate L H G α r+ctRate L H G α ℓ r
def correctionArg (L H ℓ r:ℝ):ℝ:=(-F L H r)*(3*ℓ/r)^2
def correction (L H G ℓ r:ℝ):ℝ:=3*r^2/(16*π*G*L^3)*F L H r*log (correctionArg L H ℓ r)

def actionChange (L H G α ℓ t m:ℝ):ℝ:=
  bulkChange L H G t m+H^4/(4*π*G*L^5)*t+joint L H G α m+nullCT L G α ℓ m

theorem actual_GHY_cutoff_time_jet (L H G e t:ℝ):
    HasDerivAt (fun τ=>surfaceRate L H G e*τ) (surfaceRate L H G e) t:=by
  simpa using (hasDerivAt_id' t).const_mul (surfaceRate L H G e)

theorem actual_action_jet {L H G α ℓ m t:ℝ}(Lp:0<L)(Hp:0<H)(mp:0<m)(mh:m<H)(αp:0<α)(ℓp:0<ℓ)
    {M:ℝ→ℝ}{v:ℝ}(hm:HasDerivAt M v t)(M0:M t=m)
    (geom:t/2+tort L H m=0)
    (localGeom:(fun τ=>clock L H (M τ))=ᶠ[𝓝 t] id):
    HasDerivAt (fun τ=>actionChange L H G α ℓ τ (M τ)) (actionRate L H G α ℓ m) t:=by
  have D:=actual_joint_speed Lp Hp mp mh hm M0 localGeom
  rw [D] at hm
  have B:=actual_bulk_rate (G:=G) Hp mp mh hm M0 geom
  have S:HasDerivAt (fun τ:ℝ=>H^4/(4*π*G*L^5)*τ) (H^4/(4*π*G*L^5)) t:=by
    simpa using (hasDerivAt_id' t).const_mul (H^4/(4*π*G*L^5))
  have J:=actual_joint_rate (G:=G) Lp mp mh αp M0 hm
  have C:=actual_CT_rate (G:=G) Lp mp mh αp ℓp M0 hm
  exact ((B.add S).add J).add C

theorem true_BY_energy {L H G:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G):
    Tendsto (fun r=>stressB L H G r .t .t) atTop (𝓝 (energyDensity L H G)):=by
  have D:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have W0:Tendsto (fun r:ℝ=>1-(H/r)^4) atTop (𝓝 1):=by
    simpa only [zero_pow (by decide:4≠0),sub_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub (D.pow 4))
  have W:Tendsto (wcut H) atTop (𝓝 1):=by
    change Tendsto (fun r:ℝ=>sqrt (1-(H/r)^4)) atTop (𝓝 1)
    simpa only [wcut,Function.comp_def,sqrt_one] using (continuous_sqrt.continuousAt (x:=(1:ℝ))).tendsto.comp W0
  have V:Tendsto (fun r=>3*H^4/(8*π*G*L^5)*((wcut H r)^2/(1+wcut H r))) atTop
      (𝓝 (3*H^4/(8*π*G*L^5)*((1:ℝ)^2/(1+1)))):=
    tendsto_const_nhds.mul ((W.pow 2).div (tendsto_const_nhds.add W) (by norm_num))
  have E:(fun r=>stressB L H G r .t .t)=ᶠ[atTop]
        (fun r=>3*H^4/(8*π*G*L^5)*((wcut H r)^2/(1+wcut H r))):=by
    filter_upwards [eventually_gt_atTop H] with r hr
    exact (actual_cutoff_stress Lp Hp Gp hr).1
  apply Tendsto.congr' E.symm
  convert V using 1
  unfold energyDensity
  ring

theorem total_rate_identity {L H G α ℓ r:ℝ}(Lp:0<L)(Gp:0<G)(rp:0<r)(rh:r<H)(αp:0<α)(ℓp:0<ℓ):
    actionRate L H G α ℓ r=2*energyDensity L H G+correction L H G ℓ r:=by
  have fn:=f_inside Lp rp rh
  have Fp:0< -F L H r:=neg_pos.mpr fn
  have logId:log (correctionArg L H ℓ r)=log (-F L H r/α^2)+2*log (3*α*ℓ/r):=by
    rw [show correctionArg L H ℓ r=(-F L H r/α^2)*(3*α*ℓ/r)^2 by
      unfold correctionArg;field_simp [αp.ne'] <;>ring,
      log_mul (by positivity) (by positivity),log_pow]
    norm_num
  rw [actionRate,correction,logId,jointRate,ctRate,bulkRate,energyDensity]
  simp only [FD,lapseD]
  field_simp [Gp.ne',Lp.ne',rp.ne',pi_ne_zero]
  ring

theorem f_horizon_tendsto {L H:ℝ}(Lp:0<L)(Hp:0<H):
    Tendsto (F L H) (𝓝 H) (𝓝 0):=by
  rw [←(f_at_horizon Lp Hp).1]
  exact (lapse_derivative L H Hp).continuousAt

theorem arg_horizon_tendsto {L H:ℝ}(Lp:0<L)(Hp:0<H)(ℓ:ℝ):
    Tendsto (correctionArg L H ℓ) (𝓝 H) (𝓝 0):=by
  unfold correctionArg
  have A:ContinuousAt (fun r:ℝ=>(3*ℓ/r)^2) H:=(continuousAt_const.div continuousAt_id Hp.ne').pow 2
  simpa using (f_horizon_tendsto Lp Hp).neg.mul A.tendsto

theorem correction_horizon {L H G ℓ:ℝ}(Lp:0<L)(Hp:0<H)(ℓp:0<ℓ):
    Tendsto (correction L H G ℓ) (𝓝 H) (𝓝 0):=by
  have F0:=f_horizon_tendsto Lp Hp
  have A:ContinuousAt (fun r:ℝ=>log ((3*ℓ/r)^2)) H:=
    ((continuousAt_const.div continuousAt_id Hp.ne').pow 2).log (by change (3*ℓ/H)^2≠0; positivity)
  have K:Tendsto (fun r=> (-F L H r)*log (-F L H r)) (𝓝 H) (𝓝 (0:ℝ)):=by
    simpa only [Function.comp_def,neg_zero,zero_mul] using (continuous_mul_log.continuousAt.tendsto.comp F0.neg)
  have Z:Tendsto (fun r=>F L H r*log (correctionArg L H ℓ r)) (𝓝 H) (𝓝 (0:ℝ)):=by
    have E:(fun r=>F L H r*log (correctionArg L H ℓ r))=ᶠ[𝓝 H]
      (fun r=> -((-F L H r)*log (-F L H r))+F L H r*log ((3*ℓ/r)^2)):=by
      filter_upwards [eventually_gt_nhds Hp] with r rp
      by_cases h:F L H r=0
      · simp [h]
      · rw [correctionArg,log_mul (neg_ne_zero.mpr h) (by positivity)]
        ring
    have J: Tendsto (fun r=>-((-F L H r)*log (-F L H r))+F L H r*log ((3*ℓ/r)^2))
        (𝓝 H) (𝓝 (0:ℝ)):=by simpa using K.neg.add (F0.mul A.tendsto)
    exact J.congr' E.symm
  have C:ContinuousAt (fun r:ℝ=>3*r^2/(16*π*G*L^3)) H:=by fun_prop
  have W:=C.tendsto.mul Z
  have E:(fun r=>3*r^2/(16*π*G*L^3)*(F L H r*log (correctionArg L H ℓ r)))=correction L H G ℓ:=by
    funext r;unfold correction;ring
  simpa only [E,mul_zero] using W

theorem actual_late_rate {L H G α ℓ:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(αp:0<α)(ℓp:0<ℓ):
    Tendsto (actionRate L H G α ℓ) (𝓝[<] H) (𝓝 (2*energyDensity L H G)):=by
  have E:actionRate L H G α ℓ=ᶠ[𝓝[<] H](fun r=>2*energyDensity L H G+correction L H G ℓ r):=by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds Hp)] with r rh rp
    exact total_rate_identity Lp Gp rp rh αp ℓp
  apply Tendsto.congr' E.symm
  simpa using tendsto_const_nhds.add ((correction_horizon Lp Hp ℓp).mono_left nhdsWithin_le_nhds)

theorem above_late_limit {L H G α ℓ:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(αp:0<α)(ℓp:0<ℓ):
    ∀ᶠ r in 𝓝[<] H,2*energyDensity L H G<actionRate L H G α ℓ r:=by
  have P:∀ᶠ r in 𝓝[<] H,correctionArg L H ℓ r<1:=
    ((arg_horizon_tendsto Lp Hp ℓ).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [P,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds Hp)] with r h rh rp
  rw [total_rate_identity Lp Gp rp rh αp ℓp]
  apply lt_add_of_pos_right
  unfold correction
  have fn:=f_inside Lp rp rh
  have A:0<correctionArg L H ℓ r:=by unfold correctionArg;exact mul_pos (neg_pos.mpr fn) (by positivity)
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) fn) (log_neg A h)

theorem actual_late_branch {L H G α ℓ:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(αp:0<α)(ℓp:0<ℓ)
    {M:ℝ→ℝ}(inter:∀ᶠ t in atTop,M t∈Ioo 0 H)
    (eq:∀ᶠ t in atTop,clock L H (M t)=t):
    Tendsto (fun t=>actionRate L H G α ℓ (M t)) atTop (𝓝 (2*energyDensity L H G)):=
  (actual_late_rate Lp Hp Gp αp ℓp).comp (chosen_branch_late Lp Hp inter eq)

theorem actual_physical_branch {L H G α ℓ:ℝ}(Lp:0<L)(Hp:0<H)(αp:0<α)(ℓp:0<ℓ)
    {t:ℝ}(tp:0<t):
    HasDerivAt (fun s=>actionChange L H G α ℓ s (meeting Lp Hp s))
      (actionRate L H G α ℓ (meeting Lp Hp t)) t:=by
  have S:=meeting_spec Lp Hp tp
  apply actual_action_jet Lp Hp S.1.1 S.1.2 αp ℓp (actual_meeting_jet Lp Hp tp) rfl
  · unfold clock at S
    linarith [S.2]
  · filter_upwards [Ioi_mem_nhds tp] with τ hp
    exact (meeting_spec Lp Hp hp).2

theorem actual_physical_late {L H G α ℓ:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(αp:0<α)(ℓp:0<ℓ):
    Tendsto (fun t=>actionRate L H G α ℓ (meeting Lp Hp t)) atTop (𝓝 (2*energyDensity L H G)):=by
  have P:∀ᶠ t:ℝ in atTop,0<t:=eventually_gt_atTop 0
  exact actual_late_branch Lp Hp Gp αp ℓp
    (P.mono fun t h=>(meeting_spec Lp Hp h).1)
    (P.mono fun t h=>(meeting_spec Lp Hp h).2)

#print axioms actual_physical_branch
#print axioms actual_physical_late
#print axioms actual_action_jet
#print axioms actual_late_branch
#print axioms true_BY_energy
#print axioms total_rate_identity
#print axioms actual_late_rate
#print axioms above_late_limit
end AdS5CFT4.Gauge.CAPlanar
