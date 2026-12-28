import AdS5CFT4.Moduli.D3ShellIsraelGeometry
import AdS5CFT4.Moduli.D3UniformShellWave
/-! True one-sided data of the distributed D3 harmonic shell.
The continuous induced metric has different radial derivatives.
The common increasing-r normal defines the outer-minus-inner
Israel jump; the resulting tensor has NO angular surface stress. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Israel
open Real Matrix Set MeasureTheory
open scoped Matrix BigOperators

def shellH(h Q R r:ℝ):ℝ:=h+radialWarp Q R r
def innerH(h Q R:ℝ):ℝ→ℝ:=fun _=>h+Q/R^4
def outerH(h Q:ℝ):ℝ→ℝ:=fun r=>h+Q/r^4
def shellValue(h Q R:ℝ):ℝ:=h+Q/R^4
def jumpSize(H Q R:ℝ):ℝ:=normal H*Q/(H*R^5)
def parallelProjection:Mat:=diagonal (Sum.elim (fun _=>1) (fun _=>0))

theorem true_shell_from_source {R:ℝ}(rp:0<R)(h Q:ℝ)(p:D3Transverse):
    h+distributedWarp Q R p=shellH h Q R ‖p‖:=by
  rw [actual_distributedWarp rp]
  rfl

theorem true_inside(h Q R r:ℝ)(le:r≤R):shellH h Q R r=innerH h Q R r:=by
  unfold shellH innerH;rw [inside_warp Q R r le]
theorem true_outside(h Q R r:ℝ)(le:R≤r):shellH h Q R r=outerH h Q r:=by
  unfold shellH outerH;rw [outside_warp Q R r le]

theorem shell_value_pos {h Q R:ℝ}(hn:0≤h)(qp:0<Q)(rp:0<R):0<shellValue h Q R:=by
  unfold shellValue;positivity

theorem inner_jet(h Q R r:ℝ):HasDerivAt (innerH h Q R) 0 r:=hasDerivAt_const _ _
theorem outer_jet(h Q:ℝ){r:ℝ}(rp:0<r):HasDerivAt (outerH h Q) (-4*Q/r^5) r:=by
  have J:=((hasDerivAt_const r Q).div ((hasDerivAt_id' r).fun_pow 4) (pow_ne_zero 4 rp.ne')).const_add h
  apply J.congr_deriv
  field_simp [rp.ne'] <;>ring

theorem induced_continuous_join(h Q R:ℝ):
    induced (innerH h Q R R) R=induced (outerH h Q R) R ∧
      induced (shellH h Q R R) R=induced (outerH h Q R) R:=by
  constructor
  · rfl
  · rw [true_outside _ _ _ _ le_rfl]

def curvatureJump(h Q R:ℝ):Mat:=mixedK (outerH h Q) R-mixedK (innerH h Q R) R
def jumpRows(H Q R:ℝ)(i:Ix):ℝ:=Sum.elim (fun _=>jumpSize H Q R) (fun _=> -jumpSize H Q R) i

def junction(h Q R:ℝ):Mat:=curvatureJump h Q R-Matrix.trace (curvatureJump h Q R) • (1:Mat)

theorem actual_jump(h Q R:ℝ)(hp:0<shellValue h Q R)(rp:0<R):
    curvatureJump h Q R=diagonal (jumpRows (shellValue h Q R) Q R):=by
  rw [curvatureJump,actual_mixedK (show 0<outerH h Q R from hp) rp (outer_jet h Q rp),
    actual_mixedK (show 0 < innerH h Q R R from hp) rp (inner_jet h Q R R)]
  change diagonal (kRows (shellValue h Q R) R (-4*Q/R^5))-
    diagonal (kRows (shellValue h Q R) R 0)=_
  ext i j
  by_cases e:i=j
  · subst j
    cases i <;>simp [kRows,jumpRows,jumpSize,kParallel,kSphere] <;>
      field_simp [hp.ne',rp.ne'] <;>ring
  · simp [Matrix.diagonal_apply,e]

theorem jump_trace(h Q R:ℝ)(hp:0<shellValue h Q R)(rp:0<R):
    Matrix.trace (curvatureJump h Q R)= -jumpSize (shellValue h Q R) Q R:=by
  rw [actual_jump h Q R hp rp]
  simp [Matrix.trace,Fintype.sum_sum_type,jumpRows]
  ring

theorem actual_israel(h Q R:ℝ)(hp:0<shellValue h Q R)(rp:0<R):
    junction h Q R=(2*jumpSize (shellValue h Q R) Q R) • parallelProjection:=by
  rw [junction,jump_trace h Q R hp rp,actual_jump h Q R hp rp]
  ext i j
  by_cases e:i=j
  · subst j
    cases i <;>simp [parallelProjection,jumpRows,Matrix.smul_apply,Matrix.one_apply] <;>ring
  · simp [parallelProjection,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,e]

#print axioms true_shell_from_source
#print axioms induced_continuous_join
#print axioms actual_jump
#print axioms actual_israel
end AdS5CFT4.Moduli.UniformShell.Israel
