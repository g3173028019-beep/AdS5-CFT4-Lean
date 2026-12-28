import AdS5CFT4.Gauge.CAChargedJoint
import AdS5CFT4.Gauge.CAChargedPatch

/-! Late classical charged WDW rate per unit planar boundary volume.
The neutral counterpart has a spacelike singularity GHY contribution;
the charged two-horizon WDW branch has two moving null joints instead.
Actual original Einstein–Maxwell density, both null joint derivatives,
and the null counterterm produce the result without assuming the
charged rate. The coordinate causal patch and standard joint/CT
action prescription are physical inputs, not a general CA theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real Filter Set
open AdS5CFT4.Moduli.Charge (phi blackF jetF Maxwell_and_flux current)
open AdS5CFT4.Gauge.CAPlanar (nullCT)
open scoped Topology

def Q (L G a:ℝ):ℝ:=a/(8*π*G*L^3)
def potentialDiff (a i o:ℝ):ℝ:=a*(1/i^2-1/o^2)
def actionChange (L G u v a α ℓ b ci co t i o:ℝ):ℝ:=
  bulkChange L G u v a b ci co t i o+joint L G u v a α i+joint L G u v a α o+
    nullCT L G α ℓ i+nullCT L G α ℓ o
def actionRate (L G u v a α ℓ i o:ℝ):ℝ:=
  A L G a o-A L G a i+(jointRate L G u v a α o+ctRate L G u v a α ℓ o)-
    (jointRate L G u v a α i+ctRate L G u v a α ℓ i)

theorem actual_FluxCharge {L r:ℝ}(hL:0<L)(hr:0<r)(H G u v a:ℝ):
    current L G (f L u v a) (phi H a) r=Q L G a:=
  (Maxwell_and_flux hL hr H a G _).2

theorem actual_potential_difference (a H:ℝ){i o:ℝ}(hi:0 < i)(ho:0 < o):
    phi H a o-phi H a i=potentialDiff a i o:=by
  unfold phi potentialDiff
  ring

theorem actual_action_jet {L G u v a α ℓ b ci co t i o:ℝ}(hL:0<L)(hu:0<u)
    (ha:a^2=chargeSq L u v)(hα:0<α)(hℓ:0<ℓ)(hb:b∈Ioo u v)
    (hi:i∈Ioo u v)(ho:o∈Ioo u v){Mi Mo:ℝ→ℝ}{wi wo:ℝ}
    (i0:Mi t=i)(o0:Mo t=o)(Di:HasDerivAt Mi wi t)(Do:HasDerivAt Mo wo t)
    (Gi:(fun t=>tort L u v a b (Mi t))=ᶠ[𝓝 t](fun t=>ci+t/2))
    (Go:(fun t=>tort L u v a b (Mo t))=ᶠ[𝓝 t](fun t=>co-t/2)):
    HasDerivAt (fun t=>actionChange L G u v a α ℓ b ci co t (Mi t) (Mo t))
      (actionRate L G u v a α ℓ i o) t:=by
  have Gi':(fun t=>tort L u v a b (Mi t))=ᶠ[𝓝 t](fun t=>ci+1*t/2):=by simpa using Gi
  have Go':(fun t=>tort L u v a b (Mo t))=ᶠ[𝓝 t](fun t=>co+(-1)*t/2):=by simpa only [neg_one_mul,neg_div,sub_eq_add_neg] using Go
  have wi0:=actual_meet_speed hL hu ha hb hi i0 Di Gi'
  have wo0:=actual_meet_speed hL hu ha hb ho o0 Do Go'
  have mi:=Gi.eq_of_nhds
  have mo:=Go.eq_of_nhds
  change tort L u v a b (Mi t)=ci+t/2 at mi
  change tort L u v a b (Mo t)=co-t/2 at mo
  rw [i0] at mi
  rw [o0] at mo
  have B0:=true_bulk_rate (G:=G) hL hu ha hb hi ho i0 o0 Di Do mi mo
  rw [wi0] at Di
  rw [wo0] at Do
  have Ji:=joint_time (G:=G) hL hu hi ha hα i0 Di
  have Jo:=joint_time (G:=G) hL hu ho ha hα o0 Do
  have Ci:=ct_time (L:=L) (G:=G) (a:=a) (u:=u) (v:=v) (hu.trans hi.1) hα hℓ i0 Di
  have Co:=ct_time (L:=L) (G:=G) (a:=a) (u:=u) (v:=v) (hu.trans ho.1) hα hℓ o0 Do
  unfold actionChange
  apply (((B0.fun_add Ji).fun_add Jo).fun_add Ci |>.fun_add Co).congr_deriv
  unfold actionRate
  ring

theorem actual_rate_identity {L G u v a α ℓ i o:ℝ}(hL:0<L)(hG:0<G)(hu:0<u)
    (ha:a^2=chargeSq L u v)(hα:0<α)(hℓ:0<ℓ)(hi:i∈Ioo u v)(ho:o∈Ioo u v):
    actionRate L G u v a α ℓ i o=Q L G a*potentialDiff a i o+
      correction L G u v a ℓ o-correction L G u v a ℓ i:=by
  unfold actionRate
  rw [affine_independent hL hu ho ha hα hℓ,affine_independent hL hu hi ha hα hℓ]
  unfold horizonJoint A Q potentialDiff fp jetF
  field_simp [hL.ne',hG.ne',(hu.trans hi.1).ne',(hu.trans ho.1).ne',Real.pi_ne_zero]
  ring

theorem actual_late_action_rate {L G u v a α ℓ b ci co:ℝ}(hL:0<L)(hG:0<G)
    (hu:0<u)(ha:a^2=chargeSq L u v)(hα:0<α)(hℓ:0<ℓ)(hb:b∈Ioo u v)
    {Mi Mo:ℝ→ℝ}(Ii:∀ᶠ t in atTop,Mi t∈Ioo u v)(Io:∀ᶠ t in atTop,Mo t∈Ioo u v)
    (Gi:∀ᶠ t in atTop,tort L u v a b (Mi t)=ci+t/2)
    (Go:∀ᶠ t in atTop,tort L u v a b (Mo t)=co-t/2):
    Tendsto (fun t=>actionRate L G u v a α ℓ (Mi t) (Mo t)) atTop (𝓝 (Q L G a*potentialDiff a u v)):=by
  have I0:= (inner_meeting_late hL hu ha hb Ii Gi).mono_right nhdsWithin_le_nhds
  have O0:= (outer_meeting_late hL hu ha hb Io Go).mono_right nhdsWithin_le_nhds
  have hv:0<v:=hu.trans (hb.1.trans hb.2)
  obtain ⟨zi,zo⟩:=two_roots hL hu (hb.1.trans hb.2) ha
  have JI: Tendsto (fun t=>correction L G u v a ℓ (Mi t)) atTop (𝓝 0):=
    (correction_horizon hu hℓ zi).comp I0
  have JO: Tendsto (fun t=>correction L G u v a ℓ (Mo t)) atTop (𝓝 0):=
    (correction_horizon hv hℓ zo).comp O0
  have C1:ContinuousAt (fun r:ℝ=>1/r^2) u:=continuousAt_const.div ((continuousAt_id (x:=u)).pow 2) (by change u^2≠0;positivity)
  have C2:ContinuousAt (fun r:ℝ=>1/r^2) v:=continuousAt_const.div ((continuousAt_id (x:=v)).pow 2) (by change v^2≠0;positivity)
  have P:Tendsto (fun t=>potentialDiff a (Mi t) (Mo t)) atTop (𝓝 (potentialDiff a u v)):=by
    exact ((C1.tendsto.comp I0).sub (C2.tendsto.comp O0)).const_mul a
  have H:=(((P.const_mul (Q L G a)).add JO).sub JI)
  have E:(fun t=>actionRate L G u v a α ℓ (Mi t) (Mo t))=ᶠ[atTop]
      (fun t=>Q L G a*potentialDiff a (Mi t) (Mo t)+correction L G u v a ℓ (Mo t)-
        correction L G u v a ℓ (Mi t)):=by
    filter_upwards [Ii,Io] with t hi ho
    exact actual_rate_identity hL hG hu ha hα hℓ hi ho
  simpa only [add_zero,sub_zero] using H.congr' E.symm

#print axioms actual_FluxCharge
#print axioms actual_action_jet
#print axioms actual_rate_identity
#print axioms actual_late_action_rate
end AdS5CFT4.Gauge.CACharged
