import AdS5CFT4.Gauge.CAChargedLate

/-! Optional electromagnetic Legendre boundary term
γ/(16πG)∫∂WDW dΣ_μ A_ν F^{μν}. Its source-free Stokes conversion
to γ/(32πG)∫√−g F² is checked using the literal original electric
solution. Goto et al. arXiv:1901.00014 eqs.2.25–2.30 (the general
Maxwell variational/Stokes identity); the present metric and
coefficients are independently five-dimensional and purely electric.
The γ=0 Dirichlet and γ=1 fixed electric flux prescriptions are
different CA actions, not two values for a unique circuit complexity.
-/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real Filter Set MeasureTheory
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Charge
open scoped Topology Interval

def EMRaw (L G u v a H r:ℝ):ℝ:=
  fiveVol L r (f L u v a r)/(16*π*G)*
    sum5 (fun j=>raised L r (f L u v a r) (exF (phi H a) r) .r j*avec (phi H a) r j)
def EMPrim (L G a H r:ℝ):ℝ:= -Q L G a*phi H a r
def EMdensity (L G a r:ℝ):ℝ:= -4*a^2/(L^3*r^3)/(16*π*G)

theorem actual_EM_surface {L G r:ℝ}(hL:0<L)(hG:0<G)(hr:0<r)(u v a H:ℝ):
    EMRaw L G u v a H r=EMPrim L G a H r:=by
  rw [EMRaw,fiveVol_eq hL hr,show exF (phi H a) r=electric (fluxE a r) from
      funext₂ (exterior_electric (electric_gauge H a hr))]
  simp [sum5,pure_raised,electric,avec,fluxE,EMPrim,Q]
  field_simp [hL.ne',hG.ne',hr.ne',Real.pi_ne_zero]
  ring

theorem actual_EM_primitive (L G a H:ℝ){r:ℝ}(hr:0<r):
    HasDerivAt (EMPrim L G a H) (EMdensity L G a r) r:=by
  unfold EMPrim
  apply ((electric_gauge H a hr).const_mul (-Q L G a)).congr_deriv
  unfold EMdensity Q fluxE
  ring

theorem actual_Stokes_density {L G r:ℝ}(hL:0<L)(hG:0<G)(hr:0<r)(u v a H:ℝ):
    deriv (EMRaw L G u v a H) r=
      fiveVol L r (f L u v a r)*scalarF L (mass L u v) a H r/(32*π*G):=by
  have E:EMRaw L G u v a H=ᶠ[𝓝 r] EMPrim L G a H:=by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact actual_EM_surface hL hG hs u v a H
  rw [E.deriv_eq,(actual_EM_primitive L G a H hr).deriv,fiveVol_eq hL hr,(original_scalars hL hr _ _ _).2]
  unfold EMdensity
  field_simp [hL.ne',hG.ne',hr.ne',Real.pi_ne_zero]
  ring

theorem actual_EM_integral {L G i o:ℝ}(hL:0<L)(hG:0<G)(hi:0 < i)(ho:0 < o)(u v a H:ℝ):
    (∫r in i..o, fiveVol L r (f L u v a r)*scalarF L (mass L u v) a H r/(32*π*G))=
      -(Q L G a*potentialDiff a i o):=by
  have E (r:ℝ)(hr:r∈uIcc i o):
      fiveVol L r (f L u v a r)*scalarF L (mass L u v) a H r/(32*π*G)=EMdensity L G a r:=by
    have rp:0<r:=(lt_min hi ho).trans_le hr.1
    rw [←actual_Stokes_density hL hG rp,show deriv (EMRaw L G u v a H) r=
      deriv (EMPrim L G a H) r from Filter.EventuallyEq.deriv_eq (by
        filter_upwards [eventually_gt_nhds rp] with s hs
        exact actual_EM_surface hL hG hs u v a H),
      (actual_EM_primitive L G a H rp).deriv]
  rw [intervalIntegral.integral_congr E]
  have I:IntervalIntegrable (EMdensity L G a) MeasureTheory.volume i o:=by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    have rp:0<r:=(lt_min hi ho).trans_le hr.1
    unfold EMdensity
    exact (((continuousAt_const.div (((continuousAt_id.pow 3).const_mul (L^3))) (by change L^3*r^3≠0;positivity)).div_const _)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr=>actual_EM_primitive L G a H ((lt_min hi ho).trans_le hr.1)) I]
  unfold EMPrim
  rw [show -Q L G a*phi H a o- -Q L G a*phi H a i=
      -Q L G a*(phi H a o-phi H a i) by ring,
    actual_potential_difference a H hi ho]
  ring

/-- Original local boundary variation of a bilinear electric
Legendre term added to the Dirichlet Maxwell surface variation.
P is the signed outward canonical electric density, whose actual
normalization was checked from the original field. -/
theorem ensemble_variation (γ P A dP dA:ℝ):
    -(P*dA)+deriv (fun ε:ℝ=>γ*(P+ε*dP)*(A+ε*dA)) 0=
      -(1-γ)*P*dA+γ*A*dP:=by
  have D:=(((hasDerivAt_id' (0:ℝ)).mul_const dP).const_add P).fun_mul
    (((hasDerivAt_id' (0:ℝ)).mul_const dA).const_add A)
  have J:=D.const_mul γ
  have E:(fun ε:ℝ=>γ*(P+ε*dP)*(A+ε*dA))=(fun ε:ℝ=>γ*((P+ε*dP)*(A+ε*dA))):=by funext;ring
  rw [E,J.deriv]
  simp
  ring

def EMactionRate (L G u v a α ℓ γ i o:ℝ):ℝ:=
  actionRate L G u v a α ℓ i o+γ*(-(Q L G a*potentialDiff a i o))

theorem ensemble_late {L G u v a α ℓ b ci co γ:ℝ}(hL:0<L)(hG:0<G)
    (hu:0<u)(ha:a^2=chargeSq L u v)(hα:0<α)(hℓ:0<ℓ)(hb:b∈Ioo u v)
    {Mi Mo:ℝ→ℝ}(Ii:∀ᶠ t in atTop,Mi t∈Ioo u v)(Io:∀ᶠ t in atTop,Mo t∈Ioo u v)
    (Gi:∀ᶠ t in atTop,tort L u v a b (Mi t)=ci+t/2)
    (Go:∀ᶠ t in atTop,tort L u v a b (Mo t)=co-t/2):
    Tendsto (fun t=>EMactionRate L G u v a α ℓ γ (Mi t) (Mo t)) atTop
      (𝓝 ((1-γ)*Q L G a*potentialDiff a u v)):=by
  have J:=actual_late_action_rate hL hG hu ha hα hℓ hb Ii Io Gi Go
  have I0:= (inner_meeting_late hL hu ha hb Ii Gi).mono_right nhdsWithin_le_nhds
  have O0:= (outer_meeting_late hL hu ha hb Io Go).mono_right nhdsWithin_le_nhds
  have hv:0<v:=hu.trans (hb.1.trans hb.2)
  have C1:ContinuousAt (fun r:ℝ=>1/r^2) u:=continuousAt_const.div ((continuousAt_id (x:=u)).pow 2) (by change u^2≠0;positivity)
  have C2:ContinuousAt (fun r:ℝ=>1/r^2) v:=continuousAt_const.div ((continuousAt_id (x:=v)).pow 2) (by change v^2≠0;positivity)
  have P:Tendsto (fun t=>potentialDiff a (Mi t) (Mo t)) atTop (𝓝 (potentialDiff a u v)):=by
    exact ((C1.tendsto.comp I0).sub (C2.tendsto.comp O0)).const_mul a
  have K:=J.add (((P.const_mul (Q L G a)).neg).const_mul γ)
  convert K using 2
  · unfold EMactionRate;ring
  · ring

#print axioms actual_EM_surface
#print axioms actual_Stokes_density
#print axioms actual_EM_integral
#print axioms ensemble_variation
#print axioms ensemble_late
end AdS5CFT4.Gauge.CACharged
