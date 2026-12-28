import AdS5CFT4.Gauge.TwistedIRVectorMass
import AdS5CFT4.Gauge.TwistedIRVectorStress
import AdS5CFT4.Gauge.TwistedMagneticCentral
import AdS5CFT4.Protected.KKVectorSourceUnit
/-! Independent absolute normalization of the topological mass
matrix. The original homogeneous external Maxwell kinetic density
reduces on the actual physical Surf area; the chiral charge trace
uses the four microscopic Weyl weights and prescribed Dirac index.
A three-dimensional Maxwell-CS level convention gives
μ = k/(2π K), K=1/g₃². No inference of a quantum correction to the
mass just from the finite-color correction to k. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
open Real Matrix Finset MeasureTheory
open AdS5CFT4.Gauge.TwistedMagnetic.Anomaly (traceRR integrated_mixed_trace equalTwist)
open AdS5CFT4.Protected.Cartan (mixed)
open AdS5CFT4.Protected.KK.RVector (inverseCoupling physical_source)
open scoped BigOperators
theorem actual_external_kinetic {L y:ℝ}(hl:0<L)(hy:0<y)(r u v:ℝ):
    volumeDensity (areaScale L) (A0 L) U0 r y*normSq L r y u v 0=
      2*areaScale L/y^2*(v^2-u^2):=by
  unfold normSq
  simp_rw [actual_raised,volume_fixed hl hy]
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,field,eps,invMetric,bdiag]
  field_simp [hy.ne',Real.exp_ne_zero] <;>ring
def unit(i:Fin 3):Three:=fun j=>if i=j then 1 else 0
def currentK(η:ℝ)(d:ℕ)(i j:Fin 3):ℝ:=traceRR η d equalTwist (unit i) (unit j)
theorem actual_currentK(η:ℝ)(d:ℕ)(i j:Fin 3):
    currentK η d i j=if i=j then 0 else η*(d:ℝ)/6:=by
  unfold currentK
  rw [integrated_mixed_trace]
  fin_cases i <;>fin_cases j <;>norm_num [mixed,equalTwist,unit] <;>ring
section Measure
variable {Surf:Type*}[MeasurableSpace Surf]
def compactKinetic(μ:Measure Surf)(L G:ℝ):ℝ:=∫_ :Surf,inverseCoupling L G/L*areaScale L ∂μ
theorem actual_compact_kinetic(μ:Measure Surf)[IsFiniteMeasure μ]{η:ℝ}(vol:μ.real Set.univ=2*π*η)
    (L G:ℝ):compactKinetic μ L G=2*π*η*(inverseCoupling L G/L)*areaScale L:=by
  simp [compactKinetic,vol,smul_eq_mul] <;>ring
theorem actual_planar_mass_dictionary(μ:Measure Surf)[IsFiniteMeasure μ]
    {gs α L G10 G r η:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(hη:0<η)(N:ℕ)(vol:μ.real Set.univ=2*π*η)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G)(i j:Fin 3):
    2*π*compactKinetic μ L G*mixing L i j=currentK η (N^2) i j:=by
  rw [actual_compact_kinetic μ vol,(physical_source hg ha hl ht hG hr N flux iib red).1,actual_currentK]
  unfold mixing areaScale
  push_cast
  split_ifs <;>field_simp [hl.ne',Real.pi_ne_zero] <;>ring
end Measure
theorem actual_finite_color_level_difference(η:ℝ)(N:ℕ)(hN:0<N)(i j:Fin 3):
    currentK η (N^2) i j-currentK η (AdS5CFT4.Gauge.Anomaly.adjointDim N) i j=
      if i=j then 0 else η/6:=by
  have E:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)+1=(N:ℝ)^2:=by
    exact_mod_cast AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N hN
  rw [actual_currentK,actual_currentK]
  push_cast
  split_ifs
  · ring
  · linear_combination -(η/6)*E
#print axioms actual_external_kinetic
#print axioms actual_planar_mass_dictionary
#print axioms actual_finite_color_level_difference
end AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
