import AdS5CFT4.Gauge.STULongStateBinding
/-! Exact comparison of the finite-dimensional closed state RHS
and the original complex Fourier matter accelerations. The metric
derivative used by the scalar equations is the actual constrained
derivative, not an independently chosen trace profile. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def matterAt(P:CoupledProfile)(r:ℝ):RadialMatter where
  L:=P.L
  B:=P.B r
  x:=fun i=>P.x i r
  Bp:=P.BD r
  xp:=fun i=>P.xD i r
  q:=P.q
theorem matterAt_physical{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r):
    matterAt P r=actualMatter Q (horizonM Q h) r:=by
  unfold matterAt actualMatter
  rw [E.L,E.B r hr,E.Bp r hr]
  congr 1
  · funext i;exact E.X i r hr
  · funext i;exact E.Xp i r hr
  · funext i;rw [E.q i,STUHelicalExterior.charge];ring
theorem actual_trace_jet(P:CoupledProfile)(r:ℝ)(J:GenuineAt P r):
    deriv (tr (breathingData P)) r=(deriv P.tt r+deriv P.zz r)/2:=by
  exact ((J.tt.hasDerivAt.fun_add J.zz.hasDerivAt).div_const 2).deriv
theorem actual_trace_jet_x(P:CoupledProfile)(r:ℝ)(J:GenuineAt P r)(i:N):
    deriv (tr (cartanData P i)) r=(deriv P.tt r+deriv P.zz r)/2:=
  actual_trace_jet P r J
theorem ax_force_read(P:CoupledProfile)(r:ℝ)(i:N):
    axForcePoint (P.M r) (matterAt P r) (modeAt P r) i=axionForce P i r:=by
  unfold axForcePoint axionForce matterAt modeAt mom;ring
theorem u_force_read(P:CoupledProfile)(r:ℝ)(i:N):
    uForcePoint (matterAt P r) (modeAt P r) i=potForce P i r:=rfl
theorem b_acc_read(P:CoupledProfile)(r L:ℝ)(J:GenuineAt P r):
    bAccelPoint (P.M r) (matterAt P r) (modeAt P r) (metricDr (modeAt P r)) L=
      scalarAcceleration (breathingData P) r L (breathingForce P r):=by
  unfold bAccelPoint bForcePoint breathingForce freqPoint
  simp_rw [u_force_read,ax_force_read]
  unfold scalarAcceleration freqS
  rw [actual_trace_jet P r J]
  unfold breathingData matterAt modeAt metricDr
  dsimp;ring
theorem x_acc_read(P:CoupledProfile)(r L:ℝ)(J:GenuineAt P r)(i:N):
    xAccelPoint (P.M r) (matterAt P r) (modeAt P r) (metricDr (modeAt P r)) L i=
      scalarAcceleration (cartanData P i) r L (projectC (fun j=>cartanForce P j r) i):=by
  unfold xAccelPoint xForcePoint freqPoint cartanForce
  simp_rw [u_force_read,ax_force_read]
  unfold scalarAcceleration freqS
  rw [actual_trace_jet_x P r J i]
  unfold cartanData matterAt modeAt metricDr
  dsimp;ring
theorem ax_acc_read(P:CoupledProfile)(r L:ℝ)(i:N):
    axAccelPoint (P.M r) (matterAt P r) (modeAt P r) L i=axionAcceleration (axionData P i) r L:=by
  unfold axAccelPoint axionAcceleration freqPoint freqA mom dilution axionData matterAt modeAt
  dsimp
def metricSolved(P:CoupledProfile)(B:BgJet)(r:ℝ):TripleC:=
  solveCon (P.M r) B P.s (Complex.I*P.k) (rhsCon (P.M r) B (matterAt P r) (modeAt P r))
theorem stateRHS_read(P:CoupledProfile)(B:BgJet)(r L:ℝ)(Lq:N→ℝ)(J:GenuineAt P r):
    let M:=P.M r
    let Q:=matterAt P r
    let F:=modeAt P r
    let d:=metricSolved P B r
    stateRHS M B Q L Lq P.s P.k (profileState P r)=
    ![d.u,d.v,d.w,F.b.dr,bAccelPoint M Q F d L,
      (F.x 0).dr,xAccelPoint M Q F d L 0,(F.x 1).dr,xAccelPoint M Q F d L 1,
      (F.q 0).dr,axAccelPoint M Q F (Lq 0) 0,(F.q 1).dr,axAccelPoint M Q F (Lq 1) 1,
      (F.q 2).dr,axAccelPoint M Q F (Lq 2) 2]:=by
  dsimp only
  unfold stateRHS metricSolved
  rw [state_matches_trim P r J]
  dsimp only
  rw [rhsTrim]
  rfl
#print axioms matterAt_physical
#print axioms b_acc_read
#print axioms x_acc_read
#print axioms ax_acc_read
#print axioms stateRHS_read
end AdS5CFT4.Gauge.STULongDual
