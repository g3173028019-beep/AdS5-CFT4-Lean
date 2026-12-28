import AdS5CFT4.Gauge.STULongAccelerations
import AdS5CFT4.Gauge.STULongRadialKernels
import AdS5CFT4.Gauge.STULongConstraintReadout
/-! Bind every local coefficient of the coupled radial problem
to one and the same physical arbitrary three-charge background
on the entire open exterior. Total profile extensions outside
the exterior do not enter any local derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
structure PhysicalProfile(P:CoupledProfile)(Q:Charge)(h:ℝ):Prop where
  L : P.L=1
  A : ∀r,h<r→(P.M r).A=aPoly Q (horizonM Q h) r
  D : ∀r,h<r→(P.M r).D=dRat Q (horizonM Q h) r
  C : ∀r,h<r→(P.M r).C=pPoly Q r
  density : ∀r,h<r→(P.M r).ρ=rhoRat Q r
  B : ∀r,h<r→P.B r=bRat Q r
  X : ∀i r,h<r→P.x i r=xRat Q r i
  Bp : ∀r,h<r→P.BD r=WD Q r
  Xp : ∀i r,h<r→P.xD i r=XD Q i r
  q : ∀i,P.q i= -STUHelicalExterior.charge Q h i
def modeAt(P:CoupledProfile)(r:ℝ):FourierFields where
  s:=P.s
  k:=P.k
  t:=⟨P.tt r,deriv P.tt r,deriv (deriv P.tt) r⟩
  v:=⟨P.tz r,deriv P.tz r,deriv (deriv P.tz) r⟩
  z:=⟨P.zz r,deriv P.zz r,deriv (deriv P.zz) r⟩
  b:=⟨P.φ r,P.φD r,deriv P.φD r⟩
  x:=fun i=>⟨P.ξ i r,P.ξD i r,deriv (P.ξD i) r⟩
  q:=fun i=>⟨P.ψ i r,P.ψD i r,deriv (P.ψD i) r⟩
theorem physical_ker_B{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i):
    ker (breathingData P) r=(matterKernel Q (horizonM Q h) r:ℂ):=by
  unfold ker breathingData matterKernel
  dsimp only
  rw [E.density r hr,E.D r hr]
  have ap:0<aPoly Q (horizonM Q h) r:=by rw [←E.A r hr];exact (P.M r).Apos
  unfold rhoRat dRat
  push_cast
  field_simp [ofReal_ne_zero.mpr (Ppos (hp.trans hr) qp).ne',
    ofReal_ne_zero.mpr ap.ne',ofReal_ne_zero.mpr (hp.trans hr).ne'] <;>ring
theorem physical_ker_X{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)(i:N):
    ker (cartanData P i) r=(matterKernel Q (horizonM Q h) r:ℂ):=
  physical_ker_B E hr hp qp
theorem physical_ker_Q{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)(i:N):
    axKer (axionData P i) r=(axionKernel Q (horizonM Q h) i r:ℂ):=by
  unfold axKer rhoY axionData axionKernel
  dsimp only
  rw [E.density r hr,E.D r hr,E.B r hr,E.X i r hr,(actual_weights_rational Q (hp.trans hr) qp i).1]
  have ap:0<aPoly Q (horizonM Q h) r:=by rw [←E.A r hr];exact (P.M r).Apos
  unfold rhoRat dRat yRat
  push_cast
  field_simp [ofReal_ne_zero.mpr (Ppos (hp.trans hr) qp).ne',
    ofReal_ne_zero.mpr ap.ne',ofReal_ne_zero.mpr (hp.trans hr).ne',
    ofReal_ne_zero.mpr (Bpos (hp.trans hr) qp i).ne'] <;>ring
theorem physical_bg_jet{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i):
    HasDerivAt (ker (breathingData P)) (ker (breathingData P) r*(matterLogD Q (horizonM Q h) r:ℂ)) r:=by
  have ap:0<aPoly Q (horizonM Q h) r:=by rw [←E.A r hr];exact (P.M r).Apos
  rw [physical_ker_B E hr hp qp,←Complex.ofReal_mul]
  apply ((actual_matter_kernel_jet (hp.trans hr) qp ap).ofReal_comp).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hr] with t ht
  exact physical_ker_B E ht hp qp
theorem physical_x_jet{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)(i:N):
    HasDerivAt (ker (cartanData P i)) (ker (cartanData P i) r*(matterLogD Q (horizonM Q h) r:ℂ)) r:=
  physical_bg_jet E hr hp qp
theorem physical_ax_jet{P:CoupledProfile}{Q:Charge}{h r:ℝ}(E:PhysicalProfile P Q h)(hr:h<r)(hp:0<h)(qp:∀i,0≤Q i)(i:N):
    HasDerivAt (axKer (axionData P i)) (axKer (axionData P i) r*(axionLogD Q (horizonM Q h) i r:ℂ)) r:=by
  have ap:0<aPoly Q (horizonM Q h) r:=by rw [←E.A r hr];exact (P.M r).Apos
  rw [physical_ker_Q E hr hp qp i,←Complex.ofReal_mul]
  apply ((actual_axion_kernel_jet (hp.trans hr) qp ap i).ofReal_comp).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hr] with t ht
  exact physical_ker_Q E ht hp qp i
#print axioms physical_ker_B
#print axioms physical_ker_Q
#print axioms physical_bg_jet
#print axioms physical_ax_jet
end AdS5CFT4.Gauge.STULongDual
