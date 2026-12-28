import AdS5CFT4.Gauge.HoleographicFamily
/-! Genuine endpoint accounting for an envelope of right-hand
extremal strip segments. The interior endpoint velocity is
positively parallel to the envelope tangent; therefore the actual
canonical endpoint variation is the original local bulk area.
The fixed outer cutoff leaves only its horizontal momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.Holeography
open Real Filter Set MeasureTheory
open scoped Topology
namespace Family
def envelopeArea(S:Family)(q:ℝ):ℝ:=
  area (S.warp (S.R q 0)) (S.Dx q 0) (S.Dr q 0)
def boundaryWeight(S:Family)(q:ℝ):ℝ:=S.P q 1*S.Dx q 1

theorem tangent_readout(S:Family)(q:ℝ){c:ℝ}(cp:0<c)
    (hx:S.Vx q 0=c*S.Dx q 0)(hr:S.Vr q 0=c*S.Dr q 0):
    S.current q 0=S.envelopeArea q:=by
  let a:=S.warp (S.R q 0)
  have G:=momentum_homogeneity a (S.Dx q 0) (S.Dr q 0) c cp
  have C:0<speed a (S.Dx q 0) (S.Dr q 0):=by
    apply speed_positive
    by_contra! Z
    have R:=S.regular q 0
    rw [hx,hr,Z.1,Z.2] at R
    simp [speed,radicand] at R
  unfold current P Q envelopeArea
  rw [hx,hr,G.2.1,G.2.2]
  exact true_euler_homogeneous a _ _ C

theorem actual_fixed_radius_jet(S:Family)(q t R0:ℝ)(H:∀s,S.R s t=R0):S.Dr q t=0:=by
  have D:=S.Rq q t
  rw [show (fun s=>S.R s t)=fun _=>R0 from funext H] at D
  exact D.unique (hasDerivAt_const q R0)

theorem actual_envelope_variation(S:Family)(q:ℝ)(EL:S.IsExtremal q)(H:S.Tame q)
    (R0:ℝ)(cut:∀s,S.R s 1=R0){c:ℝ}(cp:0<c)
    (hx:S.Vx q 0=c*S.Dx q 0)(hr:S.Vr q 0=c*S.Dr q 0):
    HasDerivAt S.action (S.boundaryWeight q-S.envelopeArea q) q:=by
  have D:=S.actual_action_variation q EL H
  rw [S.tangent_readout q cp hx hr] at D
  have E:S.current q 1=S.boundaryWeight q:=by
    unfold current boundaryWeight
    rw [S.actual_fixed_radius_jet q 1 R0 cut,mul_zero,add_zero]
  rwa [E] at D

/-- This open-curve equality retains the actual endpoint segment
action. Only a periodic segment family gives closed differential
entropy without this term. -/
theorem actual_open_envelope(S:Family)(R0:ℝ)(cut:∀s,S.R s 1=R0)
    (EL:∀q∈Icc (0:ℝ) 1,S.IsExtremal q)(H:∀q∈Icc (0:ℝ) 1,S.Tame q)
    (tangent:∀q∈Icc (0:ℝ) 1,∃c:ℝ,0<c∧S.Vx q 0=c*S.Dx q 0∧S.Vr q 0=c*S.Dr q 0)
    (B:IntervalIntegrable S.boundaryWeight volume 0 1)(A:IntervalIntegrable S.envelopeArea volume 0 1):
    (∫q in (0:ℝ)..1,S.boundaryWeight q)=
      (∫q in (0:ℝ)..1,S.envelopeArea q)+S.action 1-S.action 0:=by
  have D:∀q∈Icc (0:ℝ) 1,HasDerivAt S.action (S.boundaryWeight q-S.envelopeArea q) q:=by
    intro q h
    obtain ⟨c,cp,hx,hr⟩:=tangent q h
    exact S.actual_envelope_variation q (EL q h) (H q h) R0 cut cp hx hr
  have E:∫q in (0:ℝ)..1,S.boundaryWeight q-S.envelopeArea q=S.action 1-S.action 0:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=S.action) ?_ (B.sub A)
    intro q h
    exact D q (by simpa [uIcc_of_le zero_le_one] using h)
  rw [intervalIntegral.integral_sub B A] at E
  linarith

theorem actual_periodic_envelope(S:Family)(R0:ℝ)(cut:∀s,S.R s 1=R0)
    (EL:∀q∈Icc (0:ℝ) 1,S.IsExtremal q)(H:∀q∈Icc (0:ℝ) 1,S.Tame q)
    (tangent:∀q∈Icc (0:ℝ) 1,∃c:ℝ,0<c∧S.Vx q 0=c*S.Dx q 0∧S.Vr q 0=c*S.Dr q 0)
    (B:IntervalIntegrable S.boundaryWeight volume 0 1)(A:IntervalIntegrable S.envelopeArea volume 0 1)
    (periodic:S.action 1=S.action 0):
    (∫q in (0:ℝ)..1,S.boundaryWeight q)=(∫q in (0:ℝ)..1,S.envelopeArea q):=by
  have E:=S.actual_open_envelope R0 cut EL H tangent B A
  rw [periodic] at E;linarith
end Family
#print axioms Family.tangent_readout
#print axioms Family.actual_envelope_variation
#print axioms Family.actual_open_envelope
#print axioms Family.actual_periodic_envelope
end AdS5CFT4.Gauge.Holeography
