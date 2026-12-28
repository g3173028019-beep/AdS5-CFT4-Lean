import AdS5CFT4.Gauge.CAChargedMaxwell

/-! Binding of the optional Maxwell Legendre action to the actual
moving-patch derivative (not just integrating an already supplied
rate). The Stokes density was proved from the literal original
potential and electric flux in CAChargedMaxwell. With the same WDW
geometric widths as the gravitational bulk contribution, the surface
rate has actual derivative −Q(Φ_o−Φ_i). -/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real Set MeasureTheory Filter
open scoped Interval Topology

def EB (L G u v a b r:ℝ):ℝ:=∫s in b..r,tort L u v a b s*EMdensity L G a s
def EP (L G a H b r:ℝ):ℝ:=EMPrim L G a H r-EMPrim L G a H b
def EMChange (L G u v a H b ci co t i o:ℝ):ℝ:=
  (t-2*co)*EP L G a H b o-(t+2*ci)*EP L G a H b i+
    2*(EB L G u v a b o+EB L G u v a b i)

theorem Econt {L G a r:ℝ}(hL:0<L)(hr:0<r):ContinuousAt (EMdensity L G a) r:=by
  unfold EMdensity
  exact ((continuousAt_const.div ((continuousAt_id.pow 3).const_mul (L^3))
    (by change L^3*r^3≠0;positivity)).div_const _)

theorem actual_EB {L G u v a b r:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v)(hr:r∈Ioo u v):
    HasDerivAt (EB L G u v a b) (tort L u v a b r*EMdensity L G a r) r:=by
  have C (s:ℝ)(hs:s∈Ioo u v):ContinuousAt (fun s=>tort L u v a b s*EMdensity L G a s) s:=
    (actual_tort hL hu ha hb hs).continuousAt.mul (Econt hL (hu.trans hs.1))
  have J:IntervalIntegrable (fun s=>tort L u v a b s*EMdensity L G a s) MeasureTheory.volume b r:=by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    exact (C s ((convex_Ioo u v).ordConnected.uIcc_subset hb hr hs)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right J
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo C r hr) (C r hr)

theorem true_EM_rate {L G u v a H b ci co t i o:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v)(hi:i∈Ioo u v)(ho:o∈Ioo u v)
    {Mi Mo:ℝ→ℝ}{wi wo:ℝ}(i0:Mi t=i)(o0:Mo t=o)
    (Di:HasDerivAt Mi wi t)(Do:HasDerivAt Mo wo t)
    (meet_i:tort L u v a b i=ci+t/2)(meet_o:tort L u v a b o=co-t/2):
    HasDerivAt (fun t=>EMChange L G u v a H b ci co t (Mi t) (Mo t))
      (-(Q L G a*potentialDiff a i o)) t:=by
  have Bi:=actual_EB (G:=G) hL hu ha hb hi
  have Bo:=actual_EB (G:=G) hL hu ha hb ho
  have Ai:HasDerivAt (EP L G a H b) (EMdensity L G a i) i:=
    (actual_EM_primitive L G a H (hu.trans hi.1)).sub_const _
  have Ao:HasDerivAt (EP L G a H b) (EMdensity L G a o) o:=
    (actual_EM_primitive L G a H (hu.trans ho.1)).sub_const _
  rw [←i0] at Bi Ai
  rw [←o0] at Bo Ao
  unfold EMChange
  apply (((((hasDerivAt_id' t).sub_const (2*co)).fun_mul (Ao.comp t Do)).fun_sub
    (((hasDerivAt_id' t).add_const (2*ci)).fun_mul (Ai.comp t Di))).fun_add
      (((Bo.comp t Do).fun_add (Bi.comp t Di)).const_mul 2)).congr_deriv
  rw [i0,o0,meet_i,meet_o]
  simp only [Function.comp_apply,i0,o0]
  unfold EP EMPrim
  rw [←actual_potential_difference a H (hu.trans hi.1) (hu.trans ho.1)]
  ring

theorem actual_ensemble_action_jet {L G u v a H α ℓ b ci co t i o γ:ℝ}(hL:0<L)(hu:0<u)
    (ha:a^2=chargeSq L u v)(hα:0<α)(hℓ:0<ℓ)(hb:b∈Ioo u v)
    (hi:i∈Ioo u v)(ho:o∈Ioo u v){Mi Mo:ℝ→ℝ}{wi wo:ℝ}
    (i0:Mi t=i)(o0:Mo t=o)(Di:HasDerivAt Mi wi t)(Do:HasDerivAt Mo wo t)
    (Gi:(fun t=>tort L u v a b (Mi t))=ᶠ[𝓝 t](fun t=>ci+t/2))
    (Go:(fun t=>tort L u v a b (Mo t))=ᶠ[𝓝 t](fun t=>co-t/2)):
    HasDerivAt (fun t=>actionChange L G u v a α ℓ b ci co t (Mi t) (Mo t)+
      γ*EMChange L G u v a H b ci co t (Mi t) (Mo t))
      (EMactionRate L G u v a α ℓ γ i o) t:=by
  have B0:=actual_action_jet hL hu ha hα hℓ hb hi ho i0 o0 Di Do Gi Go (G:=G)
  have mi:=Gi.eq_of_nhds
  have mo:=Go.eq_of_nhds
  change tort L u v a b (Mi t)=ci+t/2 at mi
  change tort L u v a b (Mo t)=co-t/2 at mo
  rw [i0] at mi
  rw [o0] at mo
  have B1:=true_EM_rate (G:=G) (H:=H) hL hu ha hb hi ho i0 o0 Di Do mi mo
  exact B0.fun_add (B1.const_mul γ)

#print axioms true_EM_rate
#print axioms actual_ensemble_action_jet
end AdS5CFT4.Gauge.CACharged
