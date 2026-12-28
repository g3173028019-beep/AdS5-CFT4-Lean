import AdS5CFT4.Gauge.ColliderTotal
import AdS5CFT4.SUSY.ColliderStressFree
/-! The prior SUSY stress collider projection formulas are reused
rather than counted as a new physical cancellation. The earlier
real-polarization module took the rest-frame helicity amplitudes
and c weights as inputs; our independently measured free stress
pair form factors supply exactly its three angular weights, with
a common physical phase-space scale. Arbitrary complex polarization
and two opposite Weyl detector assignments were covered separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.Collider
open Matrix Complex
open scoped BigOperators
open AdS5CFT4.SUSY.StressCollider in
def fromPolar(p:Polar):Pol:=!![(p.xx:ℂ),p.xy,p.xz;p.xy,p.yy,p.yz;p.xz,p.yz,p.zz]

open AdS5CFT4.SUSY.StressCollider in
theorem fromPolar_symm(p:Polar):(fromPolar p).IsSymm:=by
  ext i j;fin_cases i <;>fin_cases j <;>rfl

open AdS5CFT4.SUSY.StressCollider in
theorem fromPolar_trace(p:Polar)(h:trace p=0):(fromPolar p).trace=0:=by
  unfold AdS5CFT4.SUSY.StressCollider.trace at h
  simp [fromPolar,Matrix.trace,Matrix.diag,Fin.sum_univ_three]
  exact_mod_cast h

open AdS5CFT4.SUSY.StressCollider in
theorem scalar_raw_supplies(p:Polar)(e:ℝ):
    scalarIntensity (fromPolar p) e=32*e^4*centralScalar*scalarFlux p:=by
  rw [scalar_intensity]
  simp [fromPolar,axial,centralScalar,scalarFlux,AdS5CFT4.SUSY.StressCollider.scalar,Complex.normSq_ofReal]
  ring

open AdS5CFT4.SUSY.StressCollider in
theorem weyl_raw_supplies(p:Polar)(e:ℝ)(ep:0≤e):
    weylIntensity (fromPolar p) e=32*e^4*centralWeyl*fermionFlux p:=by
  rw [weyl_intensity _ _ ep (fromPolar_symm p)]
  simp [fromPolar,mixed,centralWeyl,fermionFlux,fermion,Complex.normSq_ofReal]
  ring

open AdS5CFT4.SUSY.StressCollider in
theorem vector_raw_supplies(p:Polar)(e:ℝ)(h:trace p=0):
    vectorIntensity (fromPolar p) e=32*e^4*centralVector*vectorFlux p:=by
  rw [vector_intensity _ _ (fromPolar_symm p) (fromPolar_trace p h)]
  simp [fromPolar,tensor,centralVector,vectorFlux,vector,←Complex.ofReal_sub,Complex.normSq_ofReal]
  ring

open AdS5CFT4.SUSY.StressCollider in
theorem actual_previous_weights(p:Polar)(e:ℝ)(ep:0≤e)(h:trace p=0)(color:ℕ):
    totalIntensity (fromPolar p) e color=
      32*e^4*color*(6*centralScalar*scalarFlux p+4*centralWeyl*fermionFlux p+centralVector*vectorFlux p):=by
  unfold totalIntensity
  rw [scalar_raw_supplies,weyl_raw_supplies p e ep,vector_raw_supplies p e h]
  ring

#print axioms scalar_raw_supplies
#print axioms weyl_raw_supplies
#print axioms vector_raw_supplies
#print axioms actual_previous_weights
end AdS5CFT4.Gauge.Collider
