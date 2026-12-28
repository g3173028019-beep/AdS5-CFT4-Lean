import AdS5CFT4.Gauge.CAChargedGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
/-! Actual interior tortoise integral in the charged solution.
The usual symmetric eternal WDW patch has one inner and one outer
null meeting radius. The geometric patch identification (the two
oppositely signed clocks) is physical input. From it the actual
speeds and late endpoint limits follow, not additional assumptions.
No assertion of earlier-time causal patches. -/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real Filter Set MeasureTheory
open AdS5CFT4.Moduli.Charge
open scoped Topology Interval

def f (L u v a r:ℝ):ℝ:=blackF L (mass L u v) a r
def fp (L u v a r:ℝ):ℝ:=jetF L (mass L u v) a r
def tort (L u v a b r:ℝ):ℝ:=∫s in b..r,1/f L u v a s

theorem f_jet (L u v a:ℝ){r:ℝ}(hr:0<r):
    HasDerivAt (f L u v a) (fp L u v a r) r:=blackF_jet _ _ _ hr

theorem actual_tort {L u v a b r:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v)(hr:r∈Ioo u v):
    HasDerivAt (tort L u v a b) (1/f L u v a r) r:=by
  have C (s:ℝ)(hs:s∈Ioo u v):ContinuousAt (fun s=>1/f L u v a s) s:=
    continuousAt_const.div ((f_jet L u v a (hu.trans hs.1)).continuousAt)
      (interior_negative hL hu hs.1 hs.2 ha).ne
  have B:IntervalIntegrable (fun s=>1/f L u v a s) MeasureTheory.volume b r:=by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    exact (C s ((convex_Ioo u v).ordConnected.uIcc_subset hb hr hs)).continuousWithinAt
  have M:Measurable (fun s=>1/f L u v a s):=by unfold f blackF;fun_prop
  exact intervalIntegral.integral_hasDerivAt_right B M.aestronglyMeasurable.stronglyMeasurableAtFilter (C r hr)

theorem clock_antitone {L u v a b:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v):StrictAntiOn (tort L u v a b) (Ioo u v):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun r hr=>(actual_tort hL hu ha hb hr).continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ioo] at hr
  rw [(actual_tort hL hu ha hb hr).deriv]
  exact div_neg_of_pos_of_neg (by norm_num) (interior_negative hL hu hr.1 hr.2 ha)

theorem actual_meet_speed {L u v a b t r c w:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v)(hr:r∈Ioo u v){M:ℝ→ℝ}{vel:ℝ}(M0:M t=r)
    (D:HasDerivAt M vel t)
    (eq:(fun t=>tort L u v a b (M t))=ᶠ[𝓝 t](fun t=>c+w*t/2)):
    vel=w*f L u v a r/2:=by
  have H:=actual_tort hL hu ha hb hr
  rw [←M0] at H
  have J:deriv (fun t=>tort L u v a b (M t)) t=w/2:=by
    rw [eq.deriv_eq]
    have K:=(((hasDerivAt_id' t).const_mul w).div_const 2).const_add c
    simpa using K.deriv
  change deriv (tort L u v a b ∘ M) t=w/2 at J
  rw [(H.comp t D).deriv,M0] at J
  have fn:f L u v a r≠0:=(interior_negative hL hu hr.1 hr.2 ha).ne
  field_simp [fn] at J
  linarith

theorem outer_meeting_late {L u v a b c:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v){M:ℝ→ℝ}
    (inter:∀ᶠ t in atTop,M t∈Ioo u v)
    (eq:∀ᶠ t in atTop,tort L u v a b (M t)=c-t/2):
    Tendsto M atTop (𝓝[<] v):=by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_order.2 ⟨?_,?_⟩,inter.mono fun t ht=>ht.2⟩
  · intro x hx
    let y:=max x b
    have hy:y∈Ioo u v:=⟨hb.1.trans_le (le_max_right _ _),max_lt hx hb.2⟩
    filter_upwards [inter,eq,eventually_gt_atTop (2*(c-tort L u v a b y))] with t ht hq H
    have Z:y<M t:=by
      by_contra h
      have J: tort L u v a b y≤tort L u v a b (M t):=
        (clock_antitone hL hu ha hb).antitoneOn ht hy (le_of_not_gt h)
      linarith
    exact (le_max_left _ _).trans_lt Z
  · intro x hx
    exact inter.mono fun t ht=>ht.2.trans hx

theorem inner_meeting_late {L u v a b c:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v){M:ℝ→ℝ}
    (inter:∀ᶠ t in atTop,M t∈Ioo u v)
    (eq:∀ᶠ t in atTop,tort L u v a b (M t)=c+t/2):
    Tendsto M atTop (𝓝[>] u):=by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_order.2 ⟨?_,?_⟩,inter.mono fun t ht=>ht.1⟩
  · intro x hx
    exact inter.mono fun t ht=>hx.trans ht.1
  · intro x hx
    let y:=min x b
    have hy:y∈Ioo u v:=⟨lt_min hx hb.1,(min_le_right _ _).trans_lt hb.2⟩
    filter_upwards [inter,eq,eventually_gt_atTop (2*(tort L u v a b y-c))] with t ht hq H
    have Z:M t<y:=by
      by_contra h
      have J:tort L u v a b (M t)≤tort L u v a b y:=
        (clock_antitone hL hu ha hb).antitoneOn hy ht (le_of_not_gt h)
      linarith
    exact Z.trans_le (min_le_left _ _)

#print axioms actual_tort
#print axioms actual_meet_speed
#print axioms outer_meeting_late
#print axioms inner_meeting_late
end AdS5CFT4.Gauge.CACharged
