import AdS5CFT4.Moduli.VacuumCurves
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Group.Matrix

/-! Actual real SO(6) rotations of the commuting six Hermitian scalar
vacuum. The internal symmetry is not an identified extra dimension:
here it acts on the physical finite color scalar matrices. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombR
open Matrix NormedSpace Set
open scoped BigOperators Matrix.Norms.L2Operator Topology

abbrev RGen:=Matrix (Fin 6) (Fin 6) ℝ
def action {N:ℕ}(A:RGen)(x:Positions N):Positions N:=fun a=>A.mulVec (x a)
def rot (A:RGen)(t:ℝ):RGen:=exp (t•A)

theorem rot_zero (A:RGen):rot A 0=1:=by simp [rot]

theorem rot_deriv (A:RGen):
    HasDerivAt (rot A) A 0:=by
  unfold rot
  simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const A (0:ℝ)

theorem rot_orthogonal {A:RGen}(sk:A.transpose= -A)(t:ℝ):
    (rot A t).transpose*rot A t=1:=by
  have T:(t•A).transpose= -(t•A):=by simp [sk]
  unfold rot
  rw [←Matrix.exp_transpose,T,←Matrix.exp_add_of_commute _ _
    (Commute.refl (t•A)).neg_left,neg_add_cancel,exp_zero]

theorem rot_cont (A:RGen):Continuous (rot A):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold rot
  exact (hasDerivAt_exp_smul_const A t).continuousAt

theorem det_rot_sq {A:RGen}(sk:A.transpose= -A)(t:ℝ):
    (rot A t).det^2=1:=by
  have H:=congrArg Matrix.det (rot_orthogonal sk t)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at H
  simpa [pow_two] using H

theorem rot_special {A:RGen}(sk:A.transpose= -A)(t:ℝ):
    (rot A t).det=1:=by
  have C:Continuous (fun s:ℝ=>(rot A s).det):=(rot_cont A).matrix_det
  have H:=det_rot_sq sk t
  rcases (sq_eq_sq_iff_eq_or_eq_neg (a:=(rot A t).det) (b:=(1:ℝ))).mp (by simpa using H) with h|h
  · exact h
  · have E:(rot A 0).det=1:=by rw [rot_zero,det_one]
    have D:∃s:ℝ,(rot A s).det=0:=by
      have M:(0:ℝ)∈Set.uIcc ((rot A 0).det) ((rot A t).det):=by rw [E,h];norm_num
      have J:=intermediate_value_uIcc (a:=0) (b:=t) C.continuousOn M
      exact ⟨J.choose,J.choose_spec.2⟩
    obtain ⟨s,hs⟩:=D
    have F:=det_rot_sq sk s
    rw [hs] at F
    norm_num at F

def rotatedPositions {N:ℕ}(A:RGen)(x:Positions N)(t:ℝ):Positions N:=
  action (rot A t) x

def rotatedVacuum {N:ℕ}(A:RGen)(x:Positions N)(t:ℝ):Scalars N:=
  diagonalScalars (rotatedPositions A x t)

theorem all_rotations_vacuum {N:ℕ}(g:ℝ)(A:RGen)(x:Positions N)(t:ℝ):
    HermitianScalars (rotatedVacuum A x t) ∧ scalarPotential g (rotatedVacuum A x t)=0:=by
  constructor
  · exact diagonalScalars_hermitian _
  · unfold rotatedVacuum scalarPotential bracket diagonalScalars
    simp [Matrix.diagonal_mul_diagonal,mul_comm]

theorem rotation_position_jet {N:ℕ}(A:RGen)(x:Positions N)(a:Fin N)(I:Fin 6):
    HasDerivAt (fun t=>rotatedPositions A x t a I) (action A x a I) 0:=by
  have J(j:Fin 6):HasDerivAt (fun t:ℝ=>rot A t I j) (A I j) 0:=by
    let l:RGen→ₗ[ℝ] ℝ:={
      toFun:=fun M=>M I j
      map_add':=by intros; rfl
      map_smul':=by intros; rfl }
    let L:=l.toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt 0 (rot_deriv A)
  unfold rotatedPositions action Matrix.mulVec dotProduct
  exact HasDerivAt.fun_sum (fun j _=>(J j).mul_const (x a j))

#print axioms rot_orthogonal
#print axioms rot_special
#print axioms all_rotations_vacuum
#print axioms rotation_position_jet
end AdS5CFT4.Moduli.CoulombR
