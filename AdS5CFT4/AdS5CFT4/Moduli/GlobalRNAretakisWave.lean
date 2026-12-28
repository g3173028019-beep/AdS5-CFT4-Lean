import AdS5CFT4.Moduli.GlobalRNAretakisHorizon
/-! Neutral minimally coupled s-wave on the actual spherical RN5. In
the round frame, the angular derivative of a scalar independent of the
S³ point is zero; the angular contribution to the covariant Hessian is
NOT zero. We contract the original computed Christoffels and inverse. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN.Aretakis
open Black Black.Ix Filter Set
open scoped Topology

def scalarDirection (i:Ix)(u:ℝ→ℝ→ℝ)(t s:ℝ):ℝ:=
  match i with
  | v=>deriv (fun w=>u w s) t
  | r=>deriv (u t) s
  | x _=>0

def physicalWave (L H a:ℝ)(u:ℝ→ℝ→ℝ)(t s:ℝ):ℝ:=
  sum5 (fun i=>sum5 (fun j=>
    inverse 1 s (RN.lapse L (RN.mass L H a) a s) i j*
      (scalarDirection i (scalarDirection j u) t s-
        sum5 (fun k=>Global.roundConnection (RN.lapse L (RN.mass L H a) a) s k i j*
          scalarDirection k u t s))))

/-- Explicit smooth jets in the regular chart. Only positive radii are
used; no coordinate blowup or division by the lapse. The two mixed
orders agree here as a stated classical regular solution assumption. -/
structure ScalarJet where
  u : ℝ→ℝ→ℝ
  dv : ℝ→ℝ→ℝ
  dr : ℝ→ℝ→ℝ
  dvv : ℝ→ℝ→ℝ
  dvr : ℝ→ℝ→ℝ
  drr : ℝ→ℝ→ℝ
  dvrr : ℝ→ℝ→ℝ
  drrr : ℝ→ℝ→ℝ
  firstV : ∀ t s, HasDerivAt (fun w=>u w s) (dv t s) t
  firstR : ∀ t s, 0<s → HasDerivAt (u t) (dr t s) s
  secondVV : ∀ t s, HasDerivAt (fun w=>dv w s) (dvv t s) t
  secondVR : ∀ t s, 0<s → HasDerivAt (fun y=>dv t y) (dvr t s) s
  secondRV : ∀ t s, HasDerivAt (fun w=>dr w s) (dvr t s) t
  secondRR : ∀ t s, 0<s → HasDerivAt (dr t) (drr t s) s
  thirdVRR : ∀ t s, 0<s → HasDerivAt (dvr t) (dvrr t s) s
  thirdRRV : ∀ t s, HasDerivAt (fun w=>drr w s) (dvrr t s) t
  thirdRRR : ∀ t s, 0<s → HasDerivAt (drr t) (drrr t s) s

def waveJet (L H a:ℝ)(U:ScalarJet)(t s:ℝ):ℝ :=
    2*U.dvr t s+3/s*U.dv t s+
      RN.lapse L (RN.mass L H a) a s*U.drr t s+
      (Charge.jetF L (RN.mass L H a) a s+
        3*RN.lapse L (RN.mass L H a) a s/s)*U.dr t s

theorem actual_s_wave(L H a:ℝ)(U:ScalarJet)(t:ℝ){s:ℝ}(sp:0<s):
    physicalWave L H a U.u t s=waveJet L H a U t s:=by
  have V:scalarDirection v U.u=U.dv:=by
    funext t s
    exact (U.firstV t s).deriv
  have R:∀ t {s:ℝ},0<s → scalarDirection r U.u t s=U.dr t s:=by
    intro t s hp
    exact (U.firstR t s hp).deriv
  have VR:scalarDirection v (scalarDirection r U.u) t s=U.dvr t s:=by
    unfold scalarDirection
    rw [show (fun w=>deriv (U.u w) s)=(fun w=>U.dr w s) by
      funext w;exact (U.firstR w s sp).deriv]
    exact (U.secondRV t s).deriv
  have RV:scalarDirection r (scalarDirection v U.u) t s=U.dvr t s:=by
    rw [V]
    exact (U.secondVR t s sp).deriv
  have RR:scalarDirection r (scalarDirection r U.u) t s=U.drr t s:=by
    unfold scalarDirection
    have E:(fun y=>deriv (U.u t) y)=ᶠ[𝓝 s] U.dr t:=by
      filter_upwards [eventually_gt_nhds sp] with y yp
      exact (U.firstR t y yp).deriv
    rw [E.deriv_eq]
    exact (U.secondRR t s sp).deriv
  unfold physicalWave
  simp only [Global.round_components sp (RN.actual_lapse_jet L (RN.mass L H a) a sp)]
  simp [sum5,inverse,symbols,Global.angular,V,scalarDirection,waveJet]
  rw [show deriv (fun w=>deriv (U.u w) s) t=U.dvr t s from VR,
    show deriv (U.dv t) s=U.dvr t s from (U.secondVR t s sp).deriv,
    show deriv (scalarDirection r U.u t) s=U.drr t s from RR,
    (U.firstR t s sp).deriv,(U.firstV t s).deriv]
  field_simp [sp.ne']
  ring

/-- The genuine physical wave equation (zero covariant Hessian trace)
on the positive radius ingoing patch. -/
def solves (L H a:ℝ)(U:ScalarJet):Prop:=
    ∀ t s, 0<s → physicalWave L H a U.u t s=0

theorem solution_waveJet {L H a:ℝ}{U:ScalarJet}(h:solves L H a U)
    (t:ℝ){s:ℝ}(sp:0<s):waveJet L H a U t s=0:=
  (actual_s_wave L H a U t sp).symm.trans (h t s sp)

#print axioms actual_s_wave
#print axioms solution_waveJet
end AdS5CFT4.Moduli.Global.RN.Aretakis
