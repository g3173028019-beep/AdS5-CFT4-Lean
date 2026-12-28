import AdS5CFT4.SUSY.MarginalQGTGap
import AdS5CFT4.SUSY.MarginalSphereMatrix

/-! Physical marginal-source normalization of the
gauge-invariant transverse tangent overlap. For two raw
dimension-four marginal scalar-primary insertion
directions, use the independently checked S³ transition
matrix element 2π² C and the same source sign on both
paths. The result is a true quantum geometric tensor
of a finite closed packet, not a Hessian of the energy. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalQGT
open MarginalSpectral Complex Real Finset
open scoped ComplexConjugate
variable {I:Type*}[Fintype I][DecidableEq I]

lemma actual_transition_cross(x y:ℂ):
    conj (-cylinderTransition x)*(-cylinderTransition y)=
      (4*π^4:ℝ)*conj x*y:=by
  rw [actual_cylinder_read,actual_cylinder_read]
  simp [Complex.real_smul,map_mul,map_ofNat]
  push_cast
  ring

theorem actual_marginal_QGT(P Q:SpectralPath I){a:I}{E:I→ℝ}
    (F:InitialFrame P a E)(G:InitialFrame Q a E)
    (C D:I→I→ℂ)(U:∀i j,P.H1 0 i j= -cylinderTransition (C i j))
    (W:∀i j,Q.H1 0 i j= -cylinderTransition (D i j)):
    pathTensor P Q a=(4*π^4:ℝ) • gapTensor a E C D:=by
  rw [actual_gap_squared P Q F G]
  unfold gapTensor
  simp only [Complex.real_smul,Finset.mul_sum,U,W]
  apply sum_congr rfl
  intro i _
  rw [actual_transition_cross]
  push_cast
  ring

#print axioms actual_transition_cross
#print axioms actual_marginal_QGT
end AdS5CFT4.SUSY.MarginalQGT
