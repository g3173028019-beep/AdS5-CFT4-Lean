import AdS5CFT4.SUSY.RieszPhysicalProjector
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! An isolated physical contour stays pole-free on an actual open matrix
neighborhood, without choosing continuous eigenvectors or labeling a
degenerate eigenspace. Actual resolvent differences and mixed integrals
are continuous on this neighborhood. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma physical_contour_free_iff{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ):
    contourFree H c r↔∀i,(h.eigenvalues i:ℂ)∉sphere c r:=by
  refine ⟨?_,physical_circle_free h c r⟩
  intro G i W
  have B: (rotate h (shift H (h.eigenvalues i))).det=0:=by
    rw [actual_shift,det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have K:(shift H (h.eigenvalues i)).det≠0:=G _ W
  simp only [rotate,det_mul] at B
  exact (mul_ne_zero (mul_ne_zero (frame_det h).2 K) (frame_det h).1) B

def freeSet(c:ℂ)(r:ℝ):Set (Mat J):={H|contourFree H c r}

theorem free_open(c:ℂ)(r:ℝ):IsOpen (freeSet c r: Set (Mat J)):=by
  apply isOpen_iff_mem_nhds.mpr
  intro H hH
  let F:(Mat J) × ℂ→ℂ:=fun p=>(shift p.1 p.2).det
  have D:Continuous F:=by
    exact ((continuous_snd.smul continuous_const).sub continuous_fst).matrix_det
  have E:∀ᶠ A in 𝓝 H,∀z∈sphere c r,F (A,z)≠0:=by
    apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
    intro z hz
    exact D.continuousAt.tendsto.eventually_ne (hH z hz)
  exact E

abbrev Free(J:Type*)[Fintype J][DecidableEq J](c:ℂ)(r:ℝ):=↥(freeSet c r:Set (Mat J))

def response(H B K:Mat J)(c:ℂ)(r:ℝ):Mat J:=
  normalizer • (∮z in C(c,r),resolvent H z*B*resolvent K z)

lemma literal_resolvent_difference{H K:Mat J}(z:ℂ)
    (hH:IsUnit (shift H z).det)(hK:IsUnit (shift K z).det):
    resolvent H z-resolvent K z=resolvent H z*(H-K)*resolvent K z:=by
  have Q: H-K=shift K z-shift H z:=by unfold shift;abel
  rw [Q]
  unfold resolvent
  rw [mul_sub,sub_mul,Matrix.mul_assoc (shift H z)⁻¹,
    Matrix.mul_nonsing_inv _ hK,mul_one,Matrix.nonsing_inv_mul _ hH,one_mul]

theorem actual_difference(H K:Mat J)(c:ℂ)(r:ℝ)(hr:0≤r)
    (hH:contourFree H c r)(hK:contourFree K c r):
    projector H c r-projector K c r=response H (H-K) K c r:=by
  unfold projector response
  rw [←smul_sub,←circleIntegral.integral_sub
    ((resolvent_contOn H c r hH).circleIntegrable hr)
    ((resolvent_contOn K c r hK).circleIntegrable hr)]
  congr 1
  apply circleIntegral.integral_congr hr
  intro z hz
  exact literal_resolvent_difference z (isUnit_iff_ne_zero.mpr (hH z hz))
    (isUnit_iff_ne_zero.mpr (hK z hz))

lemma response_smul(H B K:Mat J)(q:ℝ)(c:ℂ)(r:ℝ):
    response H (q • B) K c r=q • response H B K c r:=by
  unfold response
  simp_rw [Matrix.mul_smul,Matrix.smul_mul]
  rw [circleIntegral.integral_smul,smul_comm]


#print axioms free_open
#print axioms actual_difference
#print axioms response_smul
end AdS5CFT4.SUSY.Riesz
