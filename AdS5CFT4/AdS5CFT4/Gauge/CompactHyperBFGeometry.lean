import AdS5CFT4.Gauge.CompactHyperBFTrial
/-! The original local EAdS metric density and finite induced
boundary determinant in an orthonormal unit hyperbolic angular
frame; true compact quotient angular normalization remains a
finite measure premise and is independent of the radial calculation. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real Matrix Set MeasureTheory
open AdS5CFT4.Localization.ReplicaBlackHole (f mass H hpos exterior)
abbrev Ix:=Fin 5
def metric(F r:ℝ):Matrix Ix Ix ℝ:=diagonal fun i=>if i=0 then 1/F else if i=4 then F else r^2
def invMetric(F r:ℝ):Matrix Ix Ix ℝ:=diagonal fun i=>if i=0 then F else if i=4 then 1/F else 1/r^2
def boundaryMetric(F r:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
    diagonal fun i=>if i=3 then F else r^2
theorem original_geometry {F r:ℝ}(hF:0<F)(hr:0<r):
    metric F r*invMetric F r=1 ∧
      sqrt ((metric F r).det)=r^3 ∧
      sqrt ((boundaryMetric F r).det)=r^3*sqrt F:=by
  constructor
  · rw [metric,invMetric,diagonal_mul_diagonal]
    ext i j
    by_cases E:i=j
    · subst j;fin_cases i <;>norm_num [Matrix.one_apply,hF.ne',hr.ne']
    · simp [E,Matrix.one_apply]
  constructor
  · have E:(metric F r).det=(r^3)^2:=by
      rw [metric,det_diagonal];norm_num [Fin.prod_univ_succ]
      field_simp [hF.ne'] <;>ring
    rw [E,sqrt_sq (by positivity)]
  · have E:(boundaryMetric F r).det=(r^3)^2*F:=by
      rw [boundaryMetric,det_diagonal];norm_num [Fin.prod_univ_succ];ring
    rw [E,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
theorem original_scalar_density {q r:ℝ}(hq:0<q)(hr:H q<r)(φ:ℝ→ℝ):
    let F:=f (mass (H q)) r
    sqrt ((metric F r).det)*((invMetric F r 0 0)*(deriv φ r)^2-4*φ r^2)=bare (mass (H q)) φ r ∧
      2*sqrt ((boundaryMetric F r).det)*φ r^2=ct (mass (H q)) φ r:=by
  dsimp only
  have G:=original_geometry (exterior hq hr) ((hpos hq).trans hr)
  rw [G.2.1,G.2.2]
  unfold invMetric bare ct
  norm_num
  constructor
  · ring
  · apply Or.inl
    ring

/-- Real unit angular L² normalization for any nonzero compact
finite measure. The physical angular gradient vanishes by the
constant local-coordinate field; no false L² normalization of
the constant mode on infinite-volume H³. -/
def angularUnit {X:Type*}[MeasurableSpace X](μ:Measure X)(_x:X):ℝ:=1/sqrt (μ Set.univ).toReal
theorem actual_finite_angular_norm {X:Type*}[MeasurableSpace X](μ:Measure X)
    (finite:μ Set.univ≠⊤)(nonzero:μ Set.univ≠0):
    (∫x,(angularUnit μ x)^2 ∂μ)=1:=by
  have P:0<(μ Set.univ).toReal:=ENNReal.toReal_pos nonzero finite
  have S:0<sqrt (μ Set.univ).toReal:=sqrt_pos.mpr P
  unfold angularUnit
  rw [integral_const]
  simp only [smul_eq_mul]
  field_simp [S.ne',P.ne']
  rw [sq_sqrt P.le]
  rfl
theorem actual_angular_zero_jet {X:Type*}[MeasurableSpace X](μ:Measure X)(x:X)(s:ℝ):
    HasDerivAt (fun _:ℝ=>angularUnit μ x) 0 s:=hasDerivAt_const _ _
#print axioms original_geometry
#print axioms original_scalar_density
#print axioms actual_finite_angular_norm
end AdS5CFT4.Gauge.CompactHyperBF
