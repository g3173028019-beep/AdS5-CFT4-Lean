import AdS5CFT4.SUSY.RieszCircleKernel
import AdS5CFT4.SUSY.RieszMatrixResolvent
import Mathlib.Analysis.Normed.Operator.Mul
/-! Matrix-valued circular Bochner integral in the finite physical Hilbert
packet. The matrix entry and spectral frame are literal continuous
complex linear maps, hence commute with the contour integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Set Metric MeasureTheory
open scoped Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def contourFree(H:Mat J)(c:ℂ)(r:ℝ):Prop:=
  ∀z∈sphere c r,(shift H z).det≠0

lemma physical_circle_free{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r):contourFree H c r:=by
  intro z hz
  exact actual_det h z (fun i E=>G i (E ▸ hz))

lemma continuousAt_shift_inv{X:Type*}[TopologicalSpace X](A:X→Mat J)(z:X)
    (C:ContinuousAt A z)(G:(A z).det≠0):ContinuousAt (fun x=>(A x)⁻¹) z:=by
  refine (continuousAt_matrix_inv (A z) ?_).comp C
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ G

lemma resolvent_contOn(H:Mat J)(c:ℂ)(r:ℝ)(G:contourFree H c r):
    ContinuousOn (resolvent H) (sphere c r):=by
  intro z hz
  refine (continuousAt_shift_inv (shift H) z ?_ (G z hz)).continuousWithinAt
  unfold shift
  exact ((continuous_id.smul continuous_const).sub continuous_const).continuousAt

def entryCLM(i j:J):Mat J→L[ℂ]ℂ where
  toLinearMap:={
    toFun:=fun A=>A i j
    map_add':=by intro A B;rfl
    map_smul':=by intro q A;rfl}
  cont:=continuous_apply_apply i j

def rotatedEntryCLM{H:Mat J}(h:H.IsHermitian)(i j:J):Mat J→L[ℂ]ℂ:=
  (entryCLM i j).comp
    (ContinuousLinearMap.mulLeftRight ℂ (Mat J) (star (frame h)) (frame h))

lemma actual_entryCLM{H:Mat J}(h:H.IsHermitian)(i j:J)(A:Mat J):
    rotatedEntryCLM h i j A=rotate h A i j:=rfl

lemma contour_linear {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    [NormedAddCommGroup F][NormedSpace ℂ F][CompleteSpace F]
    (L:E→L[ℂ]F)(f:ℂ→E)(c:ℂ)(r:ℝ)(hf:CircleIntegrable f c r):
    L (∮z in C(c,r),f z)=∮z in C(c,r),L (f z):=by
  unfold circleIntegral
  rw [←L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

def projector(H:Mat J)(c:ℂ)(r:ℝ):Mat J:=
  normalizer • (∮z in C(c,r),resolvent H z)

theorem actual_projection_entries{H:Mat J}(h:H.IsHermitian)(c:ℂ)(r:ℝ)(hr:0<r)
    (G:∀i,(h.eigenvalues i:ℂ)∉sphere c r):
    rotate h (projector H c r)=diagonal (fun i=>indicator c (h.eigenvalues i) r):=by
  have CI:CircleIntegrable (resolvent H) c r:=
    (resolvent_contOn H c r (physical_circle_free h c r G)).circleIntegrable hr.le
  ext i j
  rw [projector,rotate_smul,Matrix.smul_apply]
  have E:=contour_linear (rotatedEntryCLM h i j) (resolvent H) c r CI
  change rotate h (∮z in C(c,r),resolvent H z) i j=
      ∮z in C(c,r),rotate h (resolvent H z) i j at E
  change normalizer * rotate h (∮z in C(c,r),resolvent H z) i j= _
  rw [E]
  by_cases D:i=j
  · subst j
    rw [diagonal_apply_eq,←literal_simple c (h.eigenvalues i) r hr (G i)]
    congr 1
    apply circleIntegral.integral_congr hr.le
    intro z hz
    exact (congrArg (fun A:Mat J=>A i i)
      (actual_resolvent h z (fun k E=>G k (E ▸ hz)))).trans (diagonal_apply_eq _ _)
  · rw [diagonal_apply_ne _ D]
    have A:(∮z in C(c,r),rotate h (resolvent H z) i j)=0:=by
      trans ∮z in C(c,r),(0:ℂ)
      · apply circleIntegral.integral_congr hr.le
        intro z hz
        exact (congrArg (fun A:Mat J=>A i j)
          (actual_resolvent h z (fun k E=>G k (E ▸ hz)))).trans (diagonal_apply_ne _ D)
      · simp [circleIntegral]
    rw [A,mul_zero]

#print axioms physical_circle_free
#print axioms actual_projection_entries
end AdS5CFT4.SUSY.Riesz
