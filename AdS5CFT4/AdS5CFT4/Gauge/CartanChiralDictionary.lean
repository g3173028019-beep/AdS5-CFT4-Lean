import AdS5CFT4.Gauge.CartanChiralReadout
import AdS5CFT4.Gauge.CartanChiralLandau
import AdS5CFT4.Gauge.CartanChiralPaired
/-! Two independent actual computations of the selected parity-odd
transport coefficient. Bulk tree-level covariant response is normalized
by D3 flux and the original radial action. Free finite-color Weyl
response instead uses the true torus chiral kernel rank and thermal
particle/antiparticle integral. Do NOT identify the symmetric
consistent current with either of these covariant coefficients.
The SU(N) minus-one term is visible but no quantum nonrenormalization
or interacting bulk one-loop transport is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Set Filter AdS5CFT4.Gauge.MagneticLandau
open scoped Topology
theorem actual_CME_dictionary {gs α L G10 G r H q B T:ℝ}
    (hg:0<gs) (ha:0<α) (lp:0<L) (ht:0<G10) (gp:0<G) (hr:0<r) (hp:0<H) (qp:0≤q)
    (tp:0<T) (N:ℕ) (hn:0<N) (d:Box) (bd:d.B=|B|/2)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    finiteColorCurrent d N B T (muPhysical L H q)=((N:ℝ)^2-1)/(8*Real.pi^2)*muPhysical L H q*B ∧
    Tendsto (fun R=>covariantJ L H q G B R-finiteColorCurrent d N B T (muPhysical L H q))
      atTop (𝓝 (muPhysical L H q*B/(8*Real.pi^2))) ∧
    Tendsto (consistentJ L H q G B) atTop (𝓝 ((N:ℝ)^2/(12*Real.pi^2)*muPhysical L H q*B)):=by
  have F:=finite_color_covariant_CME d N hn tp bd (μ:=muPhysical L H q)
  have D:=D3_chiral_transport (B:=B) (H:=H) (q:=q) hg ha lp ht gp hr hp qp N flux iib red
  refine ⟨F,?_,D.2⟩
  have E:=D.1.sub_const (finiteColorCurrent d N B T (muPhysical L H q))
  rw [F] at E
  have K:(N:ℝ)^2/(8*Real.pi^2)*muPhysical L H q*B-
      ((N:ℝ)^2-1)/(8*Real.pi^2)*muPhysical L H q*B=muPhysical L H q*B/(8*Real.pi^2):=by ring
  rw [K] at E
  rw [F];exact E
#print axioms actual_CME_dictionary
end AdS5CFT4.Gauge.CartanChiral
