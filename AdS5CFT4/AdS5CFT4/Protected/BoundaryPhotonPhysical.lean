import AdS5CFT4.Protected.BoundaryPhotonMaxwellEq
import AdS5CFT4.Protected.BoundaryPhotonMixed

/-! Assemble the original bulk action and literal induced
boundary F² counterterm. The radial expression's coefficient
is independently its curved Maxwell density, C=L/g₅², while
the flat boundary contraction reads two transverse field slots.
This closes the selected dynamical boundary condition without
identifying the full interacting gauged CFT with a classical
five-dimensional theory. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real Complex Matrix MeasureTheory Filter Set Finset
open scoped BigOperators Topology

def sourcePoint(z:ℝ)(x:Fin 4→ℝ):Y:=Fin.cases z x
def flatSourceCurl(q:ℝ)(p:Y):ℝ:=∑m:Fin 4,∑n:Fin 4,‖field q p m.succ n.succ‖^2
theorem actual_boundary_Fsq(q:ℝ)(hq:0<q)(p:Y)(hz:0<p 0):flatSourceCurl q p=2*q^2*(profile q (p 0))^2:=by
  unfold flatSourceCurl
  simp_rw [actual_curl q hq p hz]
  norm_num [Fin.sum_univ_succ,partialProfile]
  have H:=partial1_norm q p
  norm_num [partialProfile] at H
  rw [H];ring

def originalBulkAction(L g q ε:ℝ)(x:Fin 4→ℝ):ℝ:=∫z in Ioi ε,curvedMaxwellDensity L g q (sourcePoint z x)
theorem actual_bulk_action_read(L g q ε:ℝ)(hL:0<L)(hg:0<g)(hq:0<q)(hε:0<ε)(x:Fin 4→ℝ):
    originalBulkAction L g q ε x=regulatedAction (L/g^2) q ε:=by
  unfold originalBulkAction regulatedAction
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
  rw [true_Maxwell_actionDensity L g q hL hg hq (sourcePoint z x) (lt_trans hε hz)]
  change L/(2*g^2)*energy q z=L/g^2/2*energy q z
  ring

def fullPhysicalAction(L g μ q ε:ℝ)(x:Fin 4→ℝ):ℝ:=originalBulkAction L g q ε x+
    counter (L/g^2) μ ε/4*flatSourceCurl q (sourcePoint ε x)
theorem actual_physical_action_read(L g μ q ε:ℝ)(hL:0<L)(hg:0<g)(hq:0<q)(hε:0<ε)(x:Fin 4→ℝ):
    fullPhysicalAction L g μ q ε x=renormalizedAction (L/g^2) μ q ε:=by
  rw [fullPhysicalAction,actual_bulk_action_read L g q ε hL hg hq hε x,
    actual_boundary_Fsq q hq (sourcePoint ε x) hε]
  unfold renormalizedAction sourcePoint;simp;ring

theorem actual_physical_action_limit(L g μ q:ℝ)(hL:0<L)(hg:0<g)(hμ:0<μ)(hq:0<q)(x:Fin 4→ℝ):
    Tendsto (fun ε=>fullPhysicalAction L g μ q ε x) (𝓝[>] (0:ℝ)) (𝓝 (q^2*(L/g^2)/2*Real.log (μ/q))):=by
  apply (actual_action_limit (L/g^2) μ q hμ hq).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε using (actual_physical_action_read L g μ q ε hL hg hq hε x).symm
#print axioms actual_boundary_Fsq
#print axioms actual_bulk_action_read
#print axioms actual_physical_action_limit
end AdS5CFT4.Protected.BoundaryPhoton
