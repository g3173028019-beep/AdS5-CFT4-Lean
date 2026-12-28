import AdS5CFT4.Moduli.CoulombThresholdEuclideanInverse
/-! Selected low-momentum data determine the physical F1 lengths. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
theorem actual_finite_lowQ_geometry{N:ℕ}{α g h:ℝ}(ap:0<α)(gp:0<g)(hp:0<h)(x y:Positions (N+1))
 (sx:∀a:Fin N,rootD x (probePairIndex a)≠0)(sy:∀a:Fin N,rootD y (probePairIndex a)≠0)
 (B C:RootPair (N+1)→FullScalarFrame)
 (obs:∀k<2*N,lowQCoefficient (probeSubtractedResponse g x B) k=lowQCoefficient (probeSubtractedResponse h y C) k):
 ∃σ:Equiv.Perm (Fin N),∀j,‖centerD3 α g x 0-centerD3 α g x (σ j).succ‖=‖centerD3 α h y 0-centerD3 α h y j.succ‖:=by
 obtain ⟨σ,H⟩:=actual_finite_lowQ_inverse gp hp x y sx sy B C obs
 refine ⟨σ,?_⟩
 intro j
 rw [probe_actual_string_distance ap,probe_actual_string_distance ap,H j]
#print axioms actual_finite_lowQ_geometry
end AdS5CFT4.Moduli.CoulombThreshold
