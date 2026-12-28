import AdS5CFT4.Localization.WilsonBoundaryContourBinding
/-! An annular contour deformation with its singular constant part
removed by the actual analytic divided difference. The residue
term is retained, rather than a hypothesized jump relation. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

lemma radial_good {g r:ℝ}(R:0<r)(T:r<1)
    (H:closedBall (0:ℂ) (2-r) \ ball 0 r ⊆ good g) {v:ℂ}
    (A:r≤‖v‖)(B:‖v‖≤1):v∈good g:=by
  apply H
  rw [mem_diff,mem_closedBall,mem_ball,dist_zero_right]
  exact ⟨by linarith,not_lt.mpr A⟩

lemma circle_dslope_int(g r:ℝ)(R:0<r)
    (H:sphere (0:ℂ) r ⊆ good g)(x:ℂ):
    CircleIntegrable (dslope (logS g) x) 0 r:=by
  apply ContinuousOn.circleIntegrable'
  rw [abs_of_pos R]
  exact fun v V=>((good_analytic g (H V)).dslope x).continuousAt.continuousWithinAt

lemma inv_circle_int {r:ℝ}(R:0<r){x:ℂ}(X:‖x‖≠r):
    CircleIntegrable (fun v:ℂ=>(v-x)⁻¹) 0 r:=by
  apply ContinuousOn.circleIntegrable'
  rw [abs_of_pos R]
  apply (continuousOn_id.sub continuousOn_const).inv₀
  intro v V E
  change v-x=0 at E
  have Z:=sub_eq_zero.mp E
  subst v
  exact X (by simpa [mem_sphere] using V)

lemma cauchy_split(g r:ℝ)(R:0<r)
    (H:sphere (0:ℂ) r ⊆ good g){x:ℂ}(X:‖x‖≠r):
    Cauchy g r x=(∮v in C(0,r),dslope (logS g) x v)+logS g x*(∮v in C(0,r),(v-x)⁻¹):=by
  unfold Cauchy
  have J:CircleIntegrable (fun v:ℂ=>logS g x*(v-x)⁻¹) 0 r:=
    (inv_circle_int R X).const_mul _
  rw [←circleIntegral.integral_const_mul,←circleIntegral.integral_add (circle_dslope_int g r R H x) J]
  apply circleIntegral.integral_congr R.le
  intro v V
  have N:v≠x:=by rintro rfl;exact X (by simpa [mem_sphere] using V)
  dsimp only
  rw [dslope_of_ne _ N,slope,smul_eq_mul,vsub_eq_sub]
  ring

lemma inv_circle_outside {r:ℝ}(R:0<r){x:ℂ}(X:r<‖x‖):
    (∮v in C(0,r),(v-x)⁻¹)=0:=by
  have D:DifferentiableOn ℂ (fun v:ℂ=>(v-x)⁻¹) (closedBall (0:ℂ) r):=by
    apply (differentiableOn_id.sub (differentiableOn_const x)).inv
    intro v V E
    change v-x=0 at E
    have U:=sub_eq_zero.mp E
    subst v
    have H:‖x‖≤r:=by simpa [mem_closedBall] using V
    linarith
  exact (D.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero R.le

lemma inv_circle_inside {r:ℝ}{x:ℂ}(X:‖x‖<r):
    (∮v in C(0,r),(v-x)⁻¹)=2*π*I:=circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball] using X)

lemma dslope_deform(g r:ℝ)(R:0<r)(T:r<1)
    (H:closedBall (0:ℂ) (2-r) \ ball 0 r ⊆ good g)(x:ℂ):
    (∮v in C(0,1),dslope (logS g) x v)=(∮v in C(0,r),dslope (logS g) x v):=by
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable R T.le (Set.countable_empty)
  · intro v V
    have A:r≤‖v‖:=by simpa [mem_ball,not_lt] using V.2
    have B:‖v‖≤1:=by simpa [mem_closedBall] using V.1
    exact ((good_analytic g (radial_good R T H A B)).dslope x).continuousAt.continuousWithinAt
  · intro v V
    have A:r<‖v‖:=by simpa [mem_closedBall,not_le] using V.1.2
    have B:‖v‖<1:=by simpa [mem_ball] using V.1.1
    exact ((good_analytic g (radial_good R T H A.le B.le)).dslope x).differentiableAt

lemma deform_outside(g r:ℝ)(R:0<r)(T:r<1)
    (H:closedBall (0:ℂ) (2-r) \ ball 0 r ⊆ good g){x:ℂ}(X:1<‖x‖):
    P g x=Pr g r x:=by
  rw [P_binding]
  unfold Pr
  have A:sphere (0:ℂ) 1 ⊆ good g:=sphere_good g
  have B:sphere (0:ℂ) r ⊆ good g:=by
    intro v V
    have N:‖v‖=r:=by simpa [mem_sphere] using V
    exact radial_good R T H N.ge (N.trans_le T.le)
  rw [cauchy_split g 1 zero_lt_one A X.ne',cauchy_split g r R B (T.trans X).ne',
    inv_circle_outside zero_lt_one X,inv_circle_outside R (T.trans X)]
  simp only [mul_zero,add_zero,
    dslope_deform g r R T H]

lemma deform_inside(g r:ℝ)(R:0<r)(T:r<1)
    (H:closedBall (0:ℂ) (2-r) \ ball 0 r ⊆ good g){x:ℂ}(A:r<‖x‖)(B:‖x‖<1):
    P g x+logS g x=Pr g r x:=by
  rw [P_binding]
  unfold Pr
  have S:sphere (0:ℂ) r ⊆ good g:=by
    intro v V
    have N:‖v‖=r:=by simpa [mem_sphere] using V
    exact radial_good R T H N.ge (N.trans_le T.le)
  rw [cauchy_split g 1 zero_lt_one (sphere_good g) B.ne,cauchy_split g r R S A.ne',
    inv_circle_inside B,inv_circle_outside R A,mul_zero,add_zero,dslope_deform g r R T H]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]
  <;> ring

#print axioms deform_outside
#print axioms deform_inside
end AdS5CFT4.Localization.BoundaryDressing
