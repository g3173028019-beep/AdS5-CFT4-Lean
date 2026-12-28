import AdS5CFT4.Gauge.STULongSmoothExterior
import AdS5CFT4.Moduli.STUScalarEquations
/-! Actual local existence for the original arbitrary unequal
three-charge positive-temperature exterior. The state is built
from the physical two independent Cartan modes, not an extra
third unconstrained scalar. We retain a finite radial patch
strictly outside the horizon and make no global BVP claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def physSlope(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(x:IVPDomain):State15:=
  stateSlope (safeBase Q (horizonM Q h) qp) (physicalBGJet Q (horizonM Q h))
    (actualMatter Q (horizonM Q h)) (matterLogD Q (horizonM Q h)) (axionLogD Q (horizonM Q h)) s k x
theorem actual_phys_smooth{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s k:ℝ)(hk:k≠0)(a:State15):
    ContDiffAt ℝ 1 (physSlope Q h qp (s:ℂ) (k:ℂ)) (r,a):=by
  have ap:=physical_ap hp hr qp temp
  apply state_slope_smooth
  · exact physical_smooth_data Q _ r qp (hp.trans hr) ap
  · rw [actual_safe_base Q _ r qp (hp.trans hr) ap]
    exact actual_exterior_constraint_nonsingular hp hr qp temp s k hk
theorem actual_local_STU_state{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s k:ℝ)(hk:k≠0)(a:State15):
    ∃u:ℝ→State15,u r=a∧∃ε>0,ε<r-h∧∀t∈Ioo (r-ε) (r+ε),
      HasDerivAt u (physSlope Q h qp (s:ℂ) (k:ℂ) (t,u t)) t:=by
  have ap:=physical_ap hp hr qp temp
  have H:=physical_smooth_data Q (horizonM Q h) r qp (hp.trans hr) ap
  have hn:conDet (safeBase Q (horizonM Q h) qp r) (physicalBGJet Q (horizonM Q h) r) (s:ℂ) (Complex.I*(k:ℂ))≠0:=by
    rw [actual_safe_base Q _ r qp (hp.trans hr) ap]
    exact actual_exterior_constraint_nonsingular hp hr qp temp s k hk
  obtain ⟨u,U,δ,dp,J⟩:=local_state_exists (safeBase Q (horizonM Q h) qp) _ _ _ _ (s:ℂ) (k:ℂ) r a H hn
  let ε:=min δ ((r-h)/2)
  refine ⟨u,U,ε,lt_min dp (by linarith),(min_le_right ..).trans_lt (by linarith),?_⟩
  intro t ht
  have le:ε≤δ:=min_le_left ..
  exact J t ⟨by linarith [ht.1],by linarith [ht.2]⟩
def safeX(Q:Charge)(i:N)(r:ℝ):ℝ:=if 0<r then xRat Q r i else 0
theorem safeX_trace(Q:Charge)(qp:∀i,0≤Q i)(r:ℝ):∑i:N,safeX Q i r=0:=by
  by_cases rp:0<r
  · simpa [safeX,rp,xRat,Fin.sum_univ_three] using true_X_constraint rp qp
  · simp [safeX,rp]
def reconstructedProfile(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(u:ℝ→State15):CoupledProfile where
  L:=1
  M:=safeBase Q (horizonM Q h) qp
  B:=bRat Q
  BD:=WD Q
  x:=safeX Q
  xD:=XD Q
  q:=fun i=> -STUHelicalExterior.charge Q h i
  φ:=fun t=>u t 3
  φD:=fun t=>u t 4
  ξ:=fun i t=>((stateFields s k (u t)).x i).val
  ξD:=fun i t=>((stateFields s k (u t)).x i).dr
  ψ:=fun i t=>((stateFields s k (u t)).q i).val
  ψD:=fun i t=>((stateFields s k (u t)).q i).dr
  tt:=fun t=>u t 0
  tz:=fun t=>u t 1
  zz:=fun t=>u t 2
  s:=s
  k:=k
  xConstraint:=safeX_trace Q qp
  ξConstraint:=fun t=>(state_trace s k (u t)).1
theorem reconstructed_physical{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s k:ℂ)(u:ℝ→State15):
    PhysicalProfile (reconstructedProfile Q h qp s k u) Q h:=by
  have E (r:ℝ)(hr:h<r):safeBase Q (horizonM Q h) qp r=
      rationalBase Q (horizonM Q h) r (hp.trans hr) qp (physical_ap hp hr qp temp):=
    actual_safe_base Q _ r qp (hp.trans hr) (physical_ap hp hr qp temp)
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr;change (safeBase Q _ qp r).A=_;rw [E r hr];rfl
  · intro r hr;change (safeBase Q _ qp r).D=_;rw [E r hr];rfl
  · intro r hr;change (safeBase Q _ qp r).C=_;rw [E r hr];rfl
  · intro r hr;change (safeBase Q _ qp r).ρ=_;rw [E r hr];rfl
  · intro r hr;rfl
  · intro i r hr;change safeX Q i r=_;simp [safeX,hp.trans hr]
  · intro r hr;rfl
  · intro i r hr;rfl
  · intro i;rfl
theorem reconstructed_state(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(u:ℝ→State15):
    profileState (reconstructedProfile Q h qp s k u)=u:=by
  funext r i;fin_cases i <;>rfl
#print axioms actual_local_STU_state
#print axioms reconstructed_physical
#print axioms reconstructed_state
end AdS5CFT4.Gauge.STULongDual
