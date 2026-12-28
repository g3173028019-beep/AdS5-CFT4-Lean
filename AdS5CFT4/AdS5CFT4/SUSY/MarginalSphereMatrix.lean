import AdS5CFT4.Gauge.RCurrentDistribution

/-! Original unit-cylinder scalar transition matrix element of
a dimension-four marginal insertion. The separated scalar
three-point conformal shape and state-operator map are the
physical inputs. The external dimensions are arbitrary and
need not coincide. No assertion about descendant angular
factors, renormalized contact counterterms or large-cutoff
convergence. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpectral
open AdS5CFT4.Protected.Witten
open MeasureTheory Metric Real Filter Set
open scoped Topology

abbrev Sphere4:=sphere (0:E4) 1
abbrev Ω4:=(volume:Measure E4).toSphere

def rawTransition (C:ℂ)(a b R:ℝ)(u w:Sphere4):ℂ:=
  C*((R^(2*a)/(R^(a+b-4)*dist (R • (u:E4)) (w:E4)^(a+4-b))):ℝ)

theorem chart_read(C:ℂ)(a b:ℝ){R:ℝ}(H:1<R)(u w:Sphere4):
    rawTransition C a b R u w=
      C*((dist (u:E4) (R⁻¹ • (w:E4)))^(-(a+4-b)):ℝ):=by
  have P:0<R:=by linarith
  have D:dist (R • (u:E4)) (w:E4)=R*dist (u:E4) (R⁻¹ • (w:E4)):=by
    conv_lhs=>rw [show (w:E4)=R • (R⁻¹ • (w:E4)) by rw [smul_smul,mul_inv_cancel₀ P.ne',one_smul]]
    rw [dist_smul₀,Real.norm_of_nonneg P.le]
  have A:0<dist (u:E4) (R⁻¹ • (w:E4)):=by
    apply dist_pos.mpr
    intro J
    have V:=congrArg norm J
    rw [mem_sphere_zero_iff_norm.mp u.2,norm_smul,
      mem_sphere_zero_iff_norm.mp w.2,mul_one,Real.norm_of_nonneg (inv_nonneg.mpr P.le)] at V
    have L:1/R<1:=(div_lt_one P).2 H
    rw [one_div] at L
    linarith
  unfold rawTransition
  rw [D,mul_rpow P.le A.le,←mul_assoc,←rpow_add P,
    show a+b-4+(a+4-b)=2*a by ring,rpow_neg A.le]
  congr 1
  field_simp [(rpow_pos_of_pos P (2*a)).ne']

theorem actual_transition_limit(C:ℂ)(a b:ℝ)(u w:Sphere4):
    Tendsto (fun R=>rawTransition C a b R u w) atTop (𝓝 C):=by
  have D:ContinuousAt (fun s:ℝ=>dist (u:E4) (s • (w:E4))) 0:=by fun_prop
  have N:dist (u:E4) ((0:ℝ) • (w:E4))=1:=by
    simp [mem_sphere_zero_iff_norm.mp u.2]
  have A:ContinuousAt (fun s:ℝ=>(dist (u:E4) (s • (w:E4)))^(-(a+4-b))) 0:=
    D.rpow_const (Or.inl (by rw [N];norm_num))
  have B:=Complex.continuous_ofReal.continuousAt.comp A
  have L:Tendsto (fun R:ℝ=>C*((dist (u:E4) (R⁻¹ • (w:E4)))^(-(a+4-b)):ℝ)) atTop (𝓝 C):=by
    have U:= (B.tendsto.comp tendsto_inv_atTop_zero).const_mul C
    simpa [N] using U
  apply L.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R H
  exact (chart_read C a b H u w).symm

/-- The literal induced Euclidean unit S³ measure. The volume
normalization uses the independently checked four-ball from
the existing Witten/contact geometry, avoiding a cold wrapper. -/
lemma marginal_area : Ω4.real univ=2*π^2:=by
  rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ E4=4 by simp [E4,E],
    Contact.ball4_real (0:E4) zero_lt_one]
  norm_num;ring

def cylinderTransition (C:ℂ):ℂ:=∫ _w:Sphere4,C ∂Ω4

theorem actual_cylinder_read(C:ℂ):cylinderTransition C=(2*π^2:ℝ) • C:=by
  rw [cylinderTransition,integral_const,marginal_area]

#print axioms chart_read
#print axioms actual_transition_limit
#print axioms actual_cylinder_read
end AdS5CFT4.SUSY.MarginalSpectral
