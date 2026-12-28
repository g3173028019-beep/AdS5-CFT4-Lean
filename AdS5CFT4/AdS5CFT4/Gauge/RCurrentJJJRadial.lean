import AdS5CFT4.Gauge.RCurrentJJJVertex
import AdS5CFT4.Protected.BoundaryPhotonPhysical
/-! Bind both transverse legs to the independently checked qzK₁(qz)
Schwinger profiles of the true AdS5 Maxwell equation. The original
curved Yang–Mills density uses √g g^{ii}g^{jj}=L/z. The longitudinal
cubic vertex is an actual radial Wronskian derivative and its exact
regulated integral is an endpoint term, not a fitted Ward identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix Real MeasureTheory Set Filter
open scoped BigOperators Interval Topology
open AdS5CFT4.Protected.BoundaryPhoton

def cutoffVertex(L g5sq z qb qc:ℝ)(p e q f:Vec)(Z X Y:MatC):ℂ:=
  ∑i:Ix,∑j:Ix,((densityMetric L z*metricInv L z i i*metricInv L z j j/g5sq:ℝ):ℂ)*
    mixedEight (fun s t u=>euclideanYM
      (curvature (combine (gaugeAmp (incoming p q) Z) (transAmp e (profile qb z) X)
        (transAmp f (profile qc z) Y) s t u)
        (combinePart (gaugePart (incoming p q) Z) (transPart p e (profile qb z) (slope qb z) X)
        (transPart q f (profile qc z) (slope qc z) Y) s t u) i j))

theorem true_curved_vertex(L g5sq z qb qc:ℝ)(p e q f:Vec)(Z X Y:MatC)
    (hL:0<L)(hz:0<z)(hp:dot p e=0)(hq:dot q f=0)
    (dp:dot p p=qb^2)(dq:dot q q=qc^2):
    cutoffVertex L g5sq z qb qc p e q f Z X Y=
      colorFactor X Y Z*((L/g5sq/z)*(qc^2-qb^2)*dot e f*profile qb z*profile qc z:ℝ):=by
  unfold cutoffVertex
  simp_rw [metric_flux_factor L z hL hz]
  simp_rw [←Finset.mul_sum]
  change ((L/z/g5sq:ℝ):ℂ)*summedCubic p e q f (profile qb z) (slope qb z)
    (profile qc z) (slope qc z) Z X Y=_
  rw [actual_longitudinal_vertex p e q f _ _ _ _ Z X Y hp hq,dp,dq]
  push_cast
  ring

def wronskian(qb qc z:ℝ):ℝ:=
  (slope qb z*profile qc z-profile qb z*slope qc z)/z
theorem true_Wronskian_jet {qb qc z:ℝ}(hb:0<qb)(hc:0<qc)(hz:0<z):
    HasDerivAt (wronskian qb qc)
      ((qb^2-qc^2)*profile qb z*profile qc z/z) z:=by
  have J:=((actual_slope_jet hb hz).fun_mul (actual_profile_jet hc hz)).fun_sub
    ((actual_profile_jet hb hz).fun_mul (actual_slope_jet hc hz))
  unfold wronskian
  apply (J.div (hasDerivAt_id z) hz.ne').congr_deriv
  have A:acceleration qb z=slope qb z/z+qb^2*profile qb z:=by linarith [actual_Maxwell_radial hb hz]
  have B:acceleration qc z=slope qc z/z+qc^2*profile qc z:=by linarith [actual_Maxwell_radial hc hz]
  simp only [id_eq]
  rw [A,B]
  field_simp [hz.ne']
  ring
theorem actual_profile_continuous(q:ℝ)(hq:0<q):ContinuousOn (profile q) (Ioi (0:ℝ)):=by
  intro z hz
  exact (actual_profile_jet hq hz).continuousAt.continuousWithinAt
theorem true_Wronskian_integral {qb qc ε R:ℝ}(hb:0<qb)(hc:0<qc)(he:0<ε)(hER:ε≤R):
    (∫z in ε..R,(qb^2-qc^2)*profile qb z*profile qc z/z)=
      wronskian qb qc R-wronskian qb qc ε:=by
  have H:∀z∈uIcc ε R,0<z:=by
    intro z hz
    rw [uIcc_of_le hER] at hz
    exact he.trans_le hz.1
  have D:∀z∈uIcc ε R,HasDerivAt (wronskian qb qc)
      ((qb^2-qc^2)*profile qb z*profile qc z/z) z:=fun z hz=>true_Wronskian_jet hb hc (H z hz)
  have C:ContinuousOn (fun z=>(qb^2-qc^2)*profile qb z*profile qc z/z) (Ioi (0:ℝ)):=by
    exact (((actual_profile_continuous qb hb).const_mul (qb^2-qc^2)).mul
      (actual_profile_continuous qc hc)).div continuous_id.continuousOn
      (fun z hz=>(show 0<z from hz).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt D
    ((C.mono (fun z hz=>H z hz)).intervalIntegrable)

def regulatedVertex(L g5sq ε R qb qc:ℝ)(p e q f:Vec)(Z X Y:MatC):ℂ:=
  ∫z in ε..R,cutoffVertex L g5sq z qb qc p e q f Z X Y
theorem actual_regulated_Ward {L g5sq ε R qb qc:ℝ}(hL:0<L)(hb:0<qb)(hc:0<qc)
    (he:0<ε)(hER:ε≤R)(p e q f:Vec)(Z X Y:MatC)
    (hp:dot p e=0)(hq:dot q f=0)(dp:dot p p=qb^2)(dq:dot q q=qc^2):
    regulatedVertex L g5sq ε R qb qc p e q f Z X Y=
      -colorFactor X Y Z*((L/g5sq)*dot e f*(wronskian qb qc R-wronskian qb qc ε):ℝ):=by
  unfold regulatedVertex
  have E:(∫z in ε..R,cutoffVertex L g5sq z qb qc p e q f Z X Y)=
    ∫z in ε..R,(-colorFactor X Y Z*((L/g5sq)*dot e f:ℝ))*
      (((qb^2-qc^2)*profile qb z*profile qc z/z:ℝ):ℂ):=by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hER] at hz
    dsimp only
    rw [true_curved_vertex L g5sq z qb qc p e q f Z X Y hL (he.trans_le hz.1) hp hq dp dq]
    push_cast
    ring
  rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    true_Wronskian_integral hb hc he hER]
  push_cast
  ring

theorem slope_over_z_IR(q:ℝ)(hq:0<q):
    Tendsto (fun z:ℝ=>slope q z/z) atTop (𝓝 0):=by
  have M:=(actual_moment_IR 1).comp (arg_IR hq)
  have H:Tendsto (fun z:ℝ=> -(q^2/2)*moment 1 (arg q z)) atTop (𝓝 0):=by
    simpa using M.const_mul (-(q^2/2))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  unfold AdS5CFT4.Protected.BoundaryPhoton.slope
  field_simp [hz.ne'] <;> ring
theorem actual_Wronskian_IR(qb qc:ℝ)(hb:0<qb)(hc:0<qc):
    Tendsto (wronskian qb qc) atTop (𝓝 0):=by
  have U:=(slope_over_z_IR qb hb).mul (actual_regular_interior hc)
  have V:=(actual_regular_interior hb).mul (slope_over_z_IR qc hc)
  have H:Tendsto (fun z=>slope qb z/z*profile qc z-profile qb z*(slope qc z/z))
      atTop (𝓝 0):=by simpa using U.sub V
  apply H.congr'
  exact Eventually.of_forall fun z=>by unfold wronskian;ring

def bareWard(C ε qb qc:ℝ)(e f:Vec)(X Y Z:MatC):ℂ:=
  colorFactor X Y Z*((C*dot e f*wronskian qb qc ε:ℝ):ℂ)
theorem actual_IR_removed {L g5sq ε qb qc:ℝ}(hL:0<L)(hb:0<qb)(hc:0<qc)(he:0<ε)
    (p e q f:Vec)(Z X Y:MatC)(hp:dot p e=0)(hq:dot q f=0)(dp:dot p p=qb^2)(dq:dot q q=qc^2):
    Tendsto (fun R=>regulatedVertex L g5sq ε R qb qc p e q f Z X Y) atTop
      (𝓝 (bareWard (L/g5sq) ε qb qc e f X Y Z)):=by
  have H:=(actual_Wronskian_IR qb qc hb hc).sub_const (wronskian qb qc ε)
  have J:=((H.const_mul (L/g5sq*dot e f)).ofReal).const_mul (-colorFactor X Y Z)
  have E:Tendsto (fun R=> -colorFactor X Y Z*
      ((L/g5sq*dot e f*(wronskian qb qc R-wronskian qb qc ε):ℝ):ℂ))
    atTop (𝓝 (bareWard (L/g5sq) ε qb qc e f X Y Z)):=by
    convert J using 1 <;> simp [bareWard] <;>ring
  apply E.congr'
  filter_upwards [eventually_ge_atTop ε] with R hr using
    (actual_regulated_Ward hL hb hc he hr p e q f Z X Y hp hq dp dq).symm
#print axioms true_curved_vertex
#print axioms true_Wronskian_jet
#print axioms actual_regulated_Ward
#print axioms actual_IR_removed
end AdS5CFT4.Gauge.RCurrentJJJ
