import AdS5CFT4.Moduli.DInstantonDualDivergence
/-! Restore the arbitrary physical AdS/S5 radius to the existing unit-L
localized chart. The actual determinant supplies L^10, the orthonormal
gradients and dual nine-form supply L^-2 to the kinetic density; the
result and action-current divergence both have L^8. This is precisely
the physical prefactor in the independent quantized surface action. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton
open Real Filter Set Matrix Finset
open scoped BigOperators
open AdS5CFT4.Localization.DInstantonCoordinates AdS5CFT4.Localization.DInstantonLaplacian
open AdS5CFT4.Localization.DInstantonBPS

def physicalMetric(L:ℝ)(x:X):Matrix I I ℝ:=diagonal (fun _=>L^2/s x)
def physicalMeasure(L:ℝ)(x:X):ℝ:=sqrt (physicalMetric L x).det

theorem physical_measure_actual {L:ℝ}{x:X}(lp:0<L)(S:0<s x):
    physicalMeasure L x=L^10*volume x:=by
  unfold physicalMeasure physicalMetric volume
  rw [Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,count]
  have e:(L^2/s x)^10=(L^10/s x^5)^2:=by ring
  rw [e,sqrt_sq (by positivity)]
  ring

def scaleOne(L:ℝ)(a:One):One:=fun i=>a i/L

theorem scale_norm1 {L:ℝ}(lp:0<L)(a:One):inner1 (scaleOne L a) (scaleOne L a)=inner1 a a/L^2:=by
  unfold inner1 scaleOne
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

def physicalDualDensity(L:ℝ)(a:X)(g c:ℝ)(x:X):ℝ:=physicalMeasure L x*
  kinetic (phi a g c x) (scaleOne L (frameGrad (phi a g c) x)) (star1 (scaleOne L (dualVector a g c x)))

theorem actual_physical_density_scale {L:ℝ}{a x:X}{g c:ℝ}(lp:0<L)(S:0<s x):
    physicalDualDensity L a g c x=L^8*dualDensity a g c x:=by
  unfold physicalDualDensity dualDensity actualNine
  rw [physical_measure_actual lp S,kinetic,kinetic,hodge_isometry,hodge_isometry,scale_norm1 lp,scale_norm1 lp]
  field_simp [lp.ne']
  <;>ring

def physicalBoundaryCurrent(L:ℝ)(a:X)(g c:ℝ)(i:I)(x:X):ℝ:=L^8*boundaryCurrent a g c i x

theorem physical_volume_surface_reduction {L:ℝ}{a x:X}{g c:ℝ}(lp:0<L)(S:0<s x)(G:0<g)(C:0≤c)(Q:q a x≠0):
    physicalDualDensity L a g c x=∑i,derivative i (physicalBoundaryCurrent L a g c i) x:=by
  rw [actual_physical_density_scale lp S,actual_volume_surface_identity S G C Q,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold physicalBoundaryCurrent derivative
  rw [deriv_const_mul_field]
#print axioms physical_measure_actual
#print axioms physical_volume_surface_reduction
end AdS5CFT4.Moduli.IIB.DualInstanton
