import AdS5CFT4.Gauge.STULongPhysicalProfile
/-! Complete original finite-k matter part in radial ordinary
differential form, bound to the physical unequal-charge STU
coefficients. Each matter acceleration (breathing, two constrained
Cartan scalars, three axions) follows from its genuine divergence
equation. No thermal susceptibility/model replacement. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
structure GenuineAt(P:CoupledProfile)(r:ℝ):Prop where
  tt: DifferentiableAt ℝ P.tt r
  tz: DifferentiableAt ℝ P.tz r
  zz: DifferentiableAt ℝ P.zz r
  t2: DifferentiableAt ℝ (deriv P.tt) r
  v2: DifferentiableAt ℝ (deriv P.tz) r
  z2: DifferentiableAt ℝ (deriv P.zz) r
  b: HasDerivAt P.φ (P.φD r) r
  x: ∀i,HasDerivAt (P.ξ i) (P.ξD i r) r
  q: ∀i,HasDerivAt (P.ψ i) (P.ψD i r) r
  b2: DifferentiableAt ℝ P.φD r
  x2: ∀i,DifferentiableAt ℝ (P.ξD i) r
  q2: ∀i,DifferentiableAt ℝ (P.ψD i) r
theorem phys_BD_diff{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i):
    DifferentiableAt ℝ P.BD r:=by
  have D:HasDerivAt P.BD (WDD Q r) r:=by
    apply (WD_jet (hp.trans hr) qp).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact E.Bp t ht
  exact D.differentiableAt
theorem phys_XD_diff{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)(i:N):
    DifferentiableAt ℝ (P.xD i) r:=by
  have D:HasDerivAt (P.xD i) (XDD Q i r) r:=by
    apply (XD_jet (hp.trans hr) qp i).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact E.Xp i t ht
  exact D.differentiableAt
theorem physical_good_B{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)
    (J:GenuineAt P r):goodScalar (breathingData P) r:=by
  have K:=(physical_bg_jet E hr hp qp).differentiableAt
  have B:=(phys_BD_diff E hr hp qp).hasDerivAt.ofReal_comp.differentiableAt
  refine ⟨K.mul J.b2,?_,K.mul B⟩
  unfold tr breathingData
  exact (J.tt.add J.zz).div_const _
theorem physical_good_X{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)
    (J:GenuineAt P r)(i:N):goodScalar (cartanData P i) r:=by
  have K:=(physical_x_jet E hr hp qp i).differentiableAt
  have B:=(phys_XD_diff E hr hp qp i).hasDerivAt.ofReal_comp.differentiableAt
  refine ⟨K.mul (J.x2 i),?_,K.mul B⟩
  unfold tr cartanData
  exact (J.tt.add J.zz).div_const _
theorem physical_good_Q{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)
    (J:GenuineAt P r)(i:N):DifferentiableAt ℝ (radialCurrent (axionData P i)) r:=by
  rw [radialCurrent_eq]
  exact (physical_ax_jet E hr hp qp i).differentiableAt.mul (J.q2 i)
def allAccelerations(P:CoupledProfile)(Q:Charge)(h r:ℝ):Prop:=
  deriv P.φD r=scalarAcceleration (breathingData P) r (matterLogD Q (horizonM Q h) r) (breathingForce P r)∧
  (∀i:N,deriv (P.ξD i) r=scalarAcceleration (cartanData P i) r (matterLogD Q (horizonM Q h) r)
    (projectC (fun j=>cartanForce P j r) i))∧
  ∀i:N,deriv (P.ψD i) r=axionAcceleration (axionData P i) r (axionLogD Q (horizonM Q h) i r)
theorem physical_matter_ODE{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)
    (J:GenuineAt P r):
    actualScalarCondition P r∧actualAxionCondition P r↔allAccelerations P Q h r:=by
  rw [actual_matter_iff P r (physical_good_B E hr hp qp J) (physical_good_X E hr hp qp J) (physical_good_Q E hr hp qp J)]
  have B:=scalar_acceleration_iff (breathingData P) r (matterLogD Q (horizonM Q h) r)
    (deriv P.φD r) (breathingForce P r) (physical_bg_jet E hr hp qp) J.b2.hasDerivAt
  have X (i:N):=scalar_acceleration_iff (cartanData P i) r (matterLogD Q (horizonM Q h) r)
    (deriv (P.ξD i) r) (projectC (fun j=>cartanForce P j r) i) (physical_x_jet E hr hp qp i) (J.x2 i).hasDerivAt
  have A (i:N):=axion_acceleration_iff (axionData P i) r (axionLogD Q (horizonM Q h) i r)
    (deriv (P.ψD i) r) (physical_ax_jet E hr hp qp i) (J.q2 i).hasDerivAt
  unfold reducedMatterCondition allAccelerations
  rw [B]
  simp_rw [X,A]
#print axioms physical_matter_ODE
end AdS5CFT4.Gauge.STULongDual
