import AdS5CFT4.Moduli.SU2MonopoleTranslationJets
/-! Genuine spherical integral of the reduced one-monopole
translation/phase tangent kinetic trace. The phase metric has
no cross term with translation; θ couples only to phase speed. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real Matrix Set MeasureTheory
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)
open scoped BigOperators

def movingE(v s r:ℝ)(u n:Vec):Fin 3→Vec:=
    combinedE u (s/v) (baseD v r n) (baseB v r n)

def movingD0(v r:ℝ)(u n:Vec):Vec:=transScalar u (baseD v r n)

def movingTrace(v s r:ℝ)(u n:Vec):ℝ:=
    (∑i:Fin 3,(Matrix.trace (colour (movingE v s r u n i)*colour (movingE v s r u n i))).re)+
    (Matrix.trace (colour (movingD0 v r u n)*colour (movingD0 v r u n))).re

theorem actual_moving_trace {v r:ℝ}(vp:0<v)(rp:0<r)(s:ℝ)(u n:Vec)(nn:D3BornInfeld.sq n=1):
    movingTrace v s r u n=(D3BornInfeld.sq u+(s/v)^2)*radialDensity v r/2:=by
  have H:baseB v r n=fun i a=> -baseD v r n i a:=by
    funext i a;exact reduced_PS_bogomolny vp rp n nn i a
  unfold movingTrace movingE movingD0
  rw [trace_frob,color_square,H]
  rw [show frob (combinedE u (s/v) (baseD v r n) (fun i a=> -baseD v r n i a))/2+
      D3BornInfeld.sq (transScalar u (baseD v r n))/2=
      (frob (combinedE u (s/v) (baseD v r n) (fun i a=> -baseD v r n i a))+
        D3BornInfeld.sq (transScalar u (baseD v r n)))/2 by ring,
    actual_combined_norm,baseD_tensor rp n nn,radial_frob nn]
  rfl

def movingKinetic(v g2 s:ℝ)(u:Vec):ℝ:=
    ∫r in Ioi (0:ℝ),(4*π/g2)*r^2*movingTrace v s r u (basis 0)

theorem actual_moving_metric {v:ℝ}(vp:0<v)(g2 s:ℝ)(u:Vec):
    movingKinetic v g2 s u=mass v g2*D3BornInfeld.sq u/2+inertia v g2*s^2/2:=by
  unfold movingKinetic
  have H:(∫r in Ioi (0:ℝ),4*π/g2*r^2*movingTrace v s r u (basis 0))=
      ∫r in Ioi (0:ℝ),(4*π/g2*(D3BornInfeld.sq u+(s/v)^2)/2)*(r^2*radialDensity v r):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change 4*π/g2*r^2*movingTrace v s r u (basis 0)=_
    rw [actual_moving_trace vp hr s u _ unit_basis]
    ring
  rw [H,integral_const_mul,measured_total_radial_energy vp,true_magnetic_mass vp]
  unfold inertia
  by_cases h:g2=0
  · simp [h]
  field_simp [h,vp.ne']
  <;>ring

theorem actual_moving_theta {v r:ℝ}(vp:0<v)(rp:0<r)(s:ℝ)(u n:Vec)(nn:D3BornInfeld.sq n=1):
    (TorusCenter.wedgeTop (EBGrid (movingE v s r u n) (baseB v r n))).trace.re=
      phaseWedge v s r n:=by
  have H:baseB v r n=fun i a=> -baseD v r n i a:=by
    funext i a;exact reduced_PS_bogomolny vp rp n nn i a
  unfold movingE
  rw [H,actual_combined_theta,actual_PS_wedge vp rp s n nn,baseD_tensor rp n nn,radial_frob nn]
  unfold radialDensity
  ring

theorem phase_radius_readout {v:ℝ}(vp:0<v)(g2:ℝ):
    inertia v g2=mass v g2/v^2:=by
  rw [true_magnetic_mass vp]
  unfold inertia
  by_cases h:g2=0
  · simp [h]
  field_simp [h,vp.ne']
  <;>ring

#print axioms actual_moving_trace
#print axioms actual_moving_metric
#print axioms actual_moving_theta
#print axioms phase_radius_readout
end AdS5CFT4.Moduli.SU2Monopole.Phase
