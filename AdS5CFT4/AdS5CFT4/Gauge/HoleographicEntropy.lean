import AdS5CFT4.Gauge.HoleographicEnvelope
/-! Boundary entropy derivative from the actual full extremal
area and its fixed radial cutoff. Match a right-hand envelope
segment to the full stripe through a genuine common tangent
(with arbitrary positive reparametrization), not through a
postulated momentum dictionary. The selected smooth strip branch
and the holographic entropy prescription are physical inputs. -/
noncomputable section
namespace AdS5CFT4.Gauge.Holeography
open Real Filter Set MeasureTheory
open scoped Topology
namespace Family
def width(S:Family)(q:ℝ):ℝ:=S.X q 1-S.X q 0
def entropy(S:Family)(G:ℝ)(q:ℝ):ℝ:=S.action q/(4*G)

theorem actual_width_jet(S:Family)(q:ℝ):
    HasDerivAt S.width (S.Dx q 1-S.Dx q 0) q:=(S.Xq q 1).sub (S.Xq q 0)

theorem actual_entropy_jet(S:Family)(G q R0:ℝ)
    (EL:S.IsExtremal q)(H:S.Tame q)(cut0:∀s,S.R s 0=R0)(cut1:∀s,S.R s 1=R0)
    (W:HasDerivAt S.width 1 q):
    HasDerivAt (S.entropy G) (S.P q 1/(4*G)) q:=by
  have E:=S.actual_action_variation q EL H
  have R0':S.Dr q 0=0:=S.actual_fixed_radius_jet q 0 R0 cut0
  have R1':S.Dr q 1=0:=S.actual_fixed_radius_jet q 1 R0 cut1
  have p0:=S.actual_cyclic_constant q EL 0 (by norm_num)
  have d: S.Dx q 1-S.Dx q 0=1:=(S.actual_width_jet q).unique W
  unfold entropy
  apply (E.div_const (4*G)).congr_deriv
  unfold current
  rw [R0',R1',mul_zero,mul_zero,add_zero,add_zero,p0,←mul_sub,d,mul_one]

theorem actual_width_parameter(S:Family)(q:ℝ)(H:S.width=fun s=>s):
    HasDerivAt S.width 1 q:=by rw [H];exact hasDerivAt_id' q

/-- The match is geometric: same warp, same radial position and
positively collinear actual curve tangents. -/
def Matched(S F:Family)(q w:ℝ):Prop:=
  S.warp=F.warp∧∃t∈Icc (0:ℝ) 1,∃c:ℝ,0<c∧S.R q 0=F.R w t∧
    S.Vx q 0=c*F.Vx w t∧S.Vr q 0=c*F.Vr w t

theorem actual_matched_momentum(S F:Family)(q w:ℝ)(ES:S.IsExtremal q)(EF:F.IsExtremal w)
    (match0:S.Matched F q w):S.P q 1=F.P w 1:=by
  obtain ⟨warp,t,ht,c,cp,R0,Vx,Vr⟩:=match0
  have L:=S.actual_cyclic_constant q ES 0 (by norm_num)
  have R:=F.actual_cyclic_constant w EF t ht
  rw [←L,←R]
  unfold P
  rw [warp,R0,Vx,Vr]
  exact (momentum_homogeneity (F.warp (F.R w t)) (F.Vx w t) (F.Vr w t) c cp).2.1

def differentialEntropy(S F:Family)(G:ℝ)(w:ℝ→ℝ):ℝ:=
  ∫q in (0:ℝ)..1,deriv (F.entropy G) (w q)*S.Dx q 1

theorem actual_closed_differential_entropy(S F:Family)(G R0:ℝ)(w:ℝ→ℝ)
    (cutS:∀s,S.R s 1=R0)(cutF0:∀s,F.R s 0=R0)(cutF1:∀s,F.R s 1=R0)
    (ES:∀q∈Icc (0:ℝ) 1,S.IsExtremal q)(TS:∀q∈Icc (0:ℝ) 1,S.Tame q)
    (EF:∀q∈Icc (0:ℝ) 1,F.IsExtremal (w q))(TF:∀q∈Icc (0:ℝ) 1,F.Tame (w q))
    (W:∀q∈Icc (0:ℝ) 1,HasDerivAt F.width 1 (w q))
    (matchAll:∀q∈Icc (0:ℝ) 1,S.Matched F q (w q))
    (tangent:∀q∈Icc (0:ℝ) 1,∃c:ℝ,0<c∧S.Vx q 0=c*S.Dx q 0∧S.Vr q 0=c*S.Dr q 0)
    (B:IntervalIntegrable S.boundaryWeight volume 0 1)(A:IntervalIntegrable S.envelopeArea volume 0 1)
    (periodic:S.action 1=S.action 0):
    differentialEntropy S F G w=(∫q in (0:ℝ)..1,S.envelopeArea q)/(4*G):=by
  have H:∫q in (0:ℝ)..1,deriv (F.entropy G) (w q)*S.Dx q 1=
    ∫q in (0:ℝ)..1,S.boundaryWeight q/(4*G):=by
    apply intervalIntegral.integral_congr
    intro q h
    rw [uIcc_of_le zero_le_one] at h
    dsimp only
    rw [(F.actual_entropy_jet G (w q) R0 (EF q h) (TF q h) cutF0 cutF1 (W q h)).deriv,
      ←S.actual_matched_momentum F q (w q) (ES q h) (EF q h) (matchAll q h)]
    unfold boundaryWeight;ring
  rw [differentialEntropy,H,intervalIntegral.integral_div,
    S.actual_periodic_envelope R0 cutS ES TS tangent B A periodic]

end Family
#print axioms Family.actual_entropy_jet
#print axioms Family.actual_matched_momentum
#print axioms Family.actual_closed_differential_entropy
end AdS5CFT4.Gauge.Holeography
