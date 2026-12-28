import AdS5CFT4.Moduli.D3ShellDBIVariation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
/-! Arbitrary actual relative metric variations of the static
embedded D3, not only diagonal ones. The determinant derivative
is proved using Mathlib's exact first-order determinant polynomial
and the literal product tangent pullback. Physical variations are
the symmetric subset; the algebraic derivative holds for all B. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Israel
open Real Matrix MeasureTheory Polynomial
open scoped Matrix BigOperators

def varFull(H R:ℝ)(B:Mat)(ε:ℝ):Mat:=induced H R*(1+ε • B)
def world0(H:ℝ):WorldMat:=varyWorld H (fun _=>0) 0
def worldB(B:Mat):WorldMat:=B.submatrix Sum.inl Sum.inl
def varWorld(H R:ℝ)(B:Mat)(ε:ℝ):WorldMat:=(varFull H R B ε).submatrix Sum.inl Sum.inl

theorem original_world_pullback(H R ε:ℝ)(B:Mat):
    varWorld H R B ε=world0 H*(1+ε • worldB B):=by
  rw [varWorld,varFull,actual_rows]
  ext i j
  simp [Matrix.diagonal_mul,rows,world0,varyWorld,worldB,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply]

theorem original_world_det(H R ε:ℝ)(B:Mat):
    -(varWorld H R B ε).det=(parallel H)^4*(1+ε • worldB B).det:=by
  rw [original_world_pullback,Matrix.det_mul]
  have H0:-(world0 H).det=(parallel H)^4:=by
    rw [world0,actual_dbi_det];simp [weights]
  rw [←neg_mul,H0]

theorem one_add_det_jet(B:WorldMat):HasDerivAt (fun ε:ℝ=>(1+ε • B).det) B.trace 0:=by
  let P:ℝ[X]:=(det (1+(X:ℝ[X]) • B.map C)).divX.divX
  have H:HasDerivAt (fun ε:ℝ=>1+B.trace*ε+P.eval ε*ε^2) B.trace 0:=by
    have t:=((hasDerivAt_id' (0:ℝ)).const_mul B.trace).const_add 1
    have q:HasDerivAt (fun ε:ℝ=>P.eval ε*ε^2) 0 0:=by
      simpa using (P.hasDerivAt 0).fun_mul ((hasDerivAt_id' (0:ℝ)).fun_pow 2)
    simpa using t.fun_add q
  apply H.congr_of_eventuallyEq
  filter_upwards with ε
  exact Matrix.det_one_add_smul ε B

def matrixDBI(T H R:ℝ)(B:Mat)(ε:ℝ):ℝ:= -T*sqrt (-(varWorld H R B ε).det)
theorem matrix_dbi_jet {H:ℝ}(hp:0<H)(T R:ℝ)(B:Mat):
    HasDerivAt (matrixDBI T H R B) (-T*(parallel H)^2/2*(worldB B).trace) 0:=by
  have p:0<parallel H:=by unfold parallel;positivity
  have J:HasDerivAt (fun ε=> -(varWorld H R B ε).det)
      ((parallel H)^4*(worldB B).trace) 0:=by
    convert (one_add_det_jet (worldB B)).const_mul ((parallel H)^4) using 1
    funext ε;rw [original_world_det]
  have he:-(varWorld H R B 0).det≠0:=by rw [original_world_det];simp [p.ne']
  have hsqrt: sqrt (-(varWorld H R B 0).det)=(parallel H)^2:=by
    rw [original_world_det]
    simp only [zero_smul,add_zero,Matrix.det_one,mul_one,
      show (parallel H)^4=((parallel H)^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  have F:HasDerivAt (matrixDBI T H R B) (-T*((parallel H)^4*(worldB B).trace/
      (2*sqrt (-(varWorld H R B 0).det)))) 0:=(J.sqrt he).const_mul (-T)
  apply F.congr_deriv
  rw [hsqrt]
  field_simp [p.ne']

def matrixSmear(T H R:ℝ)(N:ℕ)(B:Mat)(ε:ℝ):ℝ:=
  ∫ _:FiveSphere,(N:ℝ)/Real.pi^3*matrixDBI T H R B ε ∂sphereMeasure

theorem source_stress_trace(T H R:ℝ)(N:ℕ)(B:Mat):
    (sourceStress T H R N*B).trace=(-N*T/angularArea H R)*(worldB B).trace:=by
  rw [sourceStress,smul_mul_assoc]
  simp [Matrix.trace,parallelProjection,Matrix.smul_apply,Fintype.sum_sum_type,
    Matrix.diagonal_mul,worldB,Finset.mul_sum]

theorem full_measured_stress_pair {H R:ℝ}(hp:0<H)(rp:0<R)(T:ℝ)(N:ℕ)(B:Mat):
    HasDerivAt (matrixSmear T H R N B)
      (Real.pi^3*shellDensity H R/2*(sourceStress T H R N*B).trace) 0:=by
  have J:HasDerivAt (matrixSmear T H R N B) ((N:ℝ)*(-T*(parallel H)^2/2*(worldB B).trace)) 0:=by
    convert (matrix_dbi_jet hp T R B).const_mul (N:ℝ) using 1
    funext ε
    rw [matrixSmear,integral_const,fiveSphere_area,smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  apply J.congr_deriv
  rw [source_stress_trace,measured_angularArea]
  have a:0<angularRadius H R:=by unfold angularRadius;positivity
  unfold shellDensity
  field_simp [a.ne',Real.pi_ne_zero]

#print axioms original_world_pullback
#print axioms matrix_dbi_jet
#print axioms full_measured_stress_pair
end AdS5CFT4.Moduli.UniformShell.Israel
