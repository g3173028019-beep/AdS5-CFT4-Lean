import AdS5CFT4.Gauge.STUSumRuleDividedJet
import AdS5CFT4.Gauge.STUSumRuleMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Construct the actual normalized local FG depth (squared).
Old u=z², G=H^(1/6)(H−M u²)^(-1/2). The exact new coordinate is
uFG=u exp ∫₀ᵘ[(G(v)−1)/v]dv. This is independently defined without
using the earlier polynomial trial α,β. Correct positive regular
radial coefficient follows from the true differential equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real Filter Set MeasureTheory AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.RenyiDisplacement
open scoped Topology Interval
def discOld(Q:Charge)(M u:ℝ):ℝ:=Harm Q u-M*u^2
def G(Q:Charge)(M u:ℝ):ℝ:= (Harm Q u)^(1/6:ℝ)*(discOld Q M u)^(-1/2:ℝ)
def g1(Q:Charge):ℝ:= -S1 Q/3
def g2(Q:Charge)(M:ℝ):ℝ:=M/2-S2 Q/3+2*S1 Q^2/9
def gd(Q:Charge)(M:ℝ):ℝ→ℝ:=Jet2.divided (G Q M) (g1 Q)
def primitive(Q:Charge)(M u:ℝ):ℝ:=∫t in (0:ℝ)..u,gd Q M t
def scaleFG(Q:Charge)(M u:ℝ):ℝ:=exp (primitive Q M u)
def coordFG(Q:Charge)(M u:ℝ):ℝ:=u*scaleFG Q M u
theorem Harm_old_jet(Q:Charge):Jet2 (Harm Q) 1 (S1 Q) (S2 Q):=by
  have E:h Q 0 0=Harm Q:=by funext u;simp [h,Z,S]
  simpa [E] using h_jet Q 0 0
theorem D_old_jet(Q:Charge)(M:ℝ):Jet2 (discOld Q M) 1 (S1 Q) (S2 Q-M):=by
  have E:disc Q M 0 0=discOld Q M:=by funext u;simp [discOld,disc,h,Z,S]
  simpa [E] using disc_jet Q M 0 0
theorem G_jet(Q:Charge)(M:ℝ):Jet2 (G Q M) 1 (g1 Q) (g2 Q M):=by
  unfold G g1 g2
  convert ((Harm_old_jet Q).unitPower (1/6)).mul ((D_old_jet Q M).unitPower (-1/2)) using 1 <;>ring
theorem gd_deriv_zero(Q:Charge)(M:ℝ):HasDerivAt (gd Q M) (g2 Q M) 0:=(G_jet Q M).divided_jet
def good(Q:Charge)(M:ℝ):Set ℝ:={u|0<Harm Q u∧0<discOld Q M u}
theorem good_open(Q:Charge)(M:ℝ):IsOpen (good Q M):=by
  have A:Continuous (Harm Q):=by unfold Harm;fun_prop
  have B:Continuous (discOld Q M):=by unfold discOld;fun_prop
  change IsOpen ({u:ℝ|0<Harm Q u}∩{u:ℝ|0<discOld Q M u})
  exact (isOpen_lt continuous_const A).inter (isOpen_lt continuous_const B)
theorem good_zero(Q:Charge)(M:ℝ):(0:ℝ)∈good Q M:=by
  simp [good,Harm,discOld]
theorem local_gd_cont {Q:Charge}{M x:ℝ}(hx:x∈good Q M):ContinuousAt (gd Q M) x:=by
  by_cases E:x=0
  · subst x;exact (gd_deriv_zero Q M).continuousAt
  · have C:ContinuousAt (G Q M) x:=by
      unfold G
      have A:ContinuousAt (Harm Q) x:=by unfold Harm;fun_prop
      have B:ContinuousAt (discOld Q M) x:=by unfold discOld;fun_prop
      exact (A.rpow_const (Or.inl hx.1.ne')).mul (B.rpow_const (Or.inl hx.2.ne'))
    have H:ContinuousAt (fun u=>(G Q M u-1)/u) x:=(C.sub continuousAt_const).div continuousAt_id E
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds E] with u hu
    simp [gd,Jet2.divided,hu]
theorem actual_primitive_local(Q:Charge)(M:ℝ):
    ∀ᶠ u:ℝ in 𝓝 0,HasDerivAt (primitive Q M) (gd Q M u) u:=by
  have O:=good_open Q M
  obtain ⟨δ,dp,B⟩:=Metric.mem_nhds_iff.mp (O.mem_nhds (good_zero Q M))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) dp] with u hu
  have H:uIcc (0:ℝ) u⊆good Q M:=by
    apply Subset.trans _ B
    have C:Convex ℝ (Metric.ball (0:ℝ) δ):=convex_ball _ _
    exact C.ordConnected.uIcc_subset (Metric.mem_ball_self dp) hu
  have C:ContinuousOn (gd Q M) (uIcc (0:ℝ) u):=fun t ht=>(local_gd_cont (H ht)).continuousWithinAt
  have I:IntervalIntegrable (gd Q M) volume 0 u:=C.intervalIntegrable
  have U:u∈good Q M:=B hu
  have E:ContinuousAt (gd Q M) u:=local_gd_cont U
  have m:StronglyMeasurableAtFilter (gd Q M) (𝓝 u) volume:=
    ContinuousAt.stronglyMeasurableAtFilter O (fun t ht=>local_gd_cont ht) u U
  exact intervalIntegral.integral_hasDerivAt_right I m E
theorem actual_primitive_jet(Q:Charge)(M:ℝ):Jet2 (primitive Q M) 0 (g1 Q) (g2 Q M/2):=by
  have J:=actual_primitive_local Q M
  have Z:HasDerivAt (primitive Q M) (gd Q M 0) 0:=J.self_of_nhds
  have Z0:gd Q M 0=g1 Q:=by simp [gd,Jet2.divided]
  refine ⟨by simp [primitive],by simpa [Z0] using Z,?_,J.mono (fun _ x=>x.differentiableAt)⟩
  have H:=gd_deriv_zero Q M
  have E:deriv (primitive Q M)=ᶠ[𝓝 0] gd Q M:=J.mono (fun u hu=>hu.deriv)
  apply (H.congr_deriv (show g2 Q M=2*(g2 Q M/2) by ring)).congr_of_eventuallyEq E
theorem scaleFG_jet(Q:Charge)(M:ℝ):Jet2 (scaleFG Q M) 1 (g1 Q) (g2 Q M/2+g1 Q^2/2):=by
  have J:=actual_primitive_jet Q M
  unfold scaleFG
  refine ⟨by rw [J.value,exp_zero],?_,?_,J.regular.mono (fun _ h=>h.exp)⟩
  · simpa [J.value] using J.first.exp
  · have H:HasDerivAt (fun u=>exp (primitive Q M u)*deriv (primitive Q M) u) (2*(g2 Q M/2+g1 Q^2/2)) 0:=by
      apply (J.first.exp.mul J.second).congr_deriv
      rw [J.value,J.first.deriv,exp_zero]
      ring
    apply H.congr_of_eventuallyEq
    filter_upwards [J.regular] with u hu
    exact hu.hasDerivAt.exp.deriv
theorem true_coord_jet(Q:Charge)(M:ℝ):
    ∀ᶠ u:ℝ in 𝓝 0,HasDerivAt (coordFG Q M) (scaleFG Q M u*G Q M u) u:=by
  have J:=actual_primitive_local Q M
  filter_upwards [J] with u hu
  unfold coordFG scaleFG
  apply ((hasDerivAt_id' u).mul hu.exp).congr_deriv
  by_cases E:u=0
  · subst u;norm_num [show G Q M 0=1 from (G_jet Q M).value]
  · simp [gd,Jet2.divided,E]
    field_simp [E]
    <;>ring
#print axioms actual_primitive_jet
#print axioms scaleFG_jet
#print axioms true_coord_jet
end AdS5CFT4.Gauge.STUSumRule
