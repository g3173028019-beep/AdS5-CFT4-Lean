import AdS5CFT4.Moduli.GlobalRNHorizon
import AdS5CFT4.Moduli.D3GlobalCasimirGeom
/-! Compute the original charged extrinsic curvature rather than
inserting the neutral boundary equation of state. At each fixed
cutoff the intrinsic cylinder is isometric to the uncharged one
with matching instantaneous lapse; the radial derivative differs,
and cancels independently in the time-time Brown–York component. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set Localized Black
open Black.Bx
open scoped BigOperators Topology
abbrev B:=Black.Bx

def effectiveMass(m a r:ℝ):ℝ:=m-qSq a/r^2

theorem actual_cutoff_lapse {L m a r:ℝ}(rp:0<r):
    lapse L m a r=Global.F L (effectiveMass m a r) r:=by
  unfold lapse Charge.blackF Global.F effectiveMass qSq
  field_simp [rp.ne'];ring

def induced(L m a r:ℝ)(i j:B):ℝ:=
    Black.metric 1 r (lapse L m a r) (Black.injectB i) (Black.injectB j)
def outwardK(L m a r:ℝ)(i j:B):ℝ:=
    -Global.roundConnection (lapse L m a) r Black.Ix.r (Black.injectB i) (Black.injectB j)/
      sqrt (lapse L m a r)
def traceK(L m a r:ℝ):ℝ:=Black.sum4 (fun i=>outwardK L m a r i i/induced L m a r i i)

theorem actual_induced(L m a r:ℝ)(i j:B):
    induced L m a r i j=match i,j with
      | t,t=> -lapse L m a r
      | y i,y j=>δ i j*r^2
      | _,_=>0:=by
  cases i <;>cases j <;>simp [induced,Black.metric,Black.injectB,δ,ite_mul,mul_ite]

theorem actual_outward {L m a r:ℝ}(rp:0<r)(fp:0<lapse L m a r)(i j:B):
    outwardK L m a r i j=match i,j with
      | t,t=> -sqrt (lapse L m a r)*Charge.jetF L m a r/2
      | y i,y j=>δ i j*r*sqrt (lapse L m a r)
      | _,_=>0:=by
  unfold outwardK
  rw [Global.round_components rp (actual_lapse_jet L m a rp)]
  have s:sqrt (lapse L m a r)≠0:=(sqrt_pos.mpr fp).ne'
  have h:(sqrt (lapse L m a r))^2=lapse L m a r:=sq_sqrt fp.le
  cases i<;>cases j<;>simp [Black.injectB,Global.angular,Black.symbols,δ,ite_mul,mul_ite]
  all_goals rw [←h]
  all_goals simp only [sqrt_sq (sqrt_nonneg _)]
  all_goals try split_ifs
  all_goals field_simp [s] <;>ring

theorem actual_trace {L m a r:ℝ}(rp:0<r)(fp:0<lapse L m a r):
    traceK L m a r=Charge.jetF L m a r/(2*sqrt (lapse L m a r))+3*sqrt (lapse L m a r)/r:=by
  unfold traceK
  simp only [actual_outward rp fp,actual_induced,Black.sum4,δ,if_true,mul_one,one_mul]
  simp [Finset.sum_const]
  have h:sqrt (lapse L m a r)^2=lapse L m a r:=sq_sqrt fp.le
  rw [←h]
  simp only [sqrt_sq (sqrt_nonneg _)]
  field_simp [rp.ne',(sqrt_pos.mpr fp).ne']

/-- Actual intrinsic angular chart metric at fixed cutoff. No radial
derivative is present in the intrinsic azimuthal curvature. -/
def boundaryMetric(L m a r:ℝ)(z:Ang 3)(i j:B):ℝ:=match i,j with
    | y i,y j=>r^2*graphMetric z i j
    | i,j=>induced L m a r i j

theorem equal_intrinsic_chart {L m a r:ℝ}(rp:0<r)(z:Ang 3)(i j:B):
    boundaryMetric L m a r z i j=Global.Casimir.boundaryMetric L (effectiveMass m a r) r z i j:=by
  cases i <;>cases j <;>simp [boundaryMetric,Global.Casimir.boundaryMetric,induced,
    Global.Casimir.induced,actual_cutoff_lapse rp]

/-- The genuine intrinsic covariant Einstein tensor is inherited from
the equal cutoff chart. The source theorem actually differentiates
that angular chart twice, so this is not a fitted charge term. -/
def intrinsicEinstein(L m a r:ℝ)(i j:B):ℝ:=
    Global.Casimir.intrinsicEinstein L (effectiveMass m a r) r i j

theorem intrinsic_time {L m a r:ℝ}(rp:0<r):
    intrinsicEinstein L m a r t t=3*lapse L m a r/r^2:=by
  rw [intrinsicEinstein,Global.Casimir.intrinsic_Einstein_actual rp,←actual_cutoff_lapse rp]

def originalStress(L m a G r:ℝ)(i j:B):ℝ:=
    (r/L)^2*(-outwardK L m a r i j+(traceK L m a r-3/L)*induced L m a r i j+
      L/2*intrinsicEinstein L m a r i j)/(8*Real.pi*G)

theorem actual_BY_time {L m a G r:ℝ}(Lp:0<L)(Gp:0<G)(rp:0<r)(fp:0<lapse L m a r):
    originalStress L m a G r t t=
      (r/L)^2*lapse L m a r*(3/L-3*sqrt (lapse L m a r)/r+3*L/(2*r^2))/(8*Real.pi*G):=by
  unfold originalStress
  rw [actual_outward rp fp,actual_trace rp fp,actual_induced,intrinsic_time rp]
  have h:sqrt (lapse L m a r)^2=lapse L m a r:=sq_sqrt fp.le
  rw [←h]
  simp only [sqrt_sq (sqrt_nonneg _)]
  field_simp [rp.ne',Lp.ne',Gp.ne',(sqrt_pos.mpr fp).ne',pi_ne_zero]
  ring

theorem actual_time_matches {L m a G r:ℝ}(Lp:0<L)(Gp:0<G)(rp:0<r)(fp:0<lapse L m a r):
    originalStress L m a G r t t=Global.Casimir.actualStress L (effectiveMass m a r) G r t t:=by
  have f:=actual_cutoff_lapse (L:=L) (m:=m) (a:=a) rp
  rw [actual_BY_time Lp Gp rp fp,f,
      (Global.Casimir.actual_stress_diagonal Lp Gp rp (f ▸ fp)).1]

#print axioms equal_intrinsic_chart
#print axioms actual_BY_time
#print axioms actual_time_matches
end AdS5CFT4.Moduli.Global.RN
