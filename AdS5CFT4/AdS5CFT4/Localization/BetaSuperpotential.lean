import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
/-! # Actual marginal beta-deformed scalar F and D equations
For real beta, use q=e^(−2πiβ) and the conventional superpotential
up to overall nonzero factor W=Tr(XYZ−q XZY). Its literal complex
matrix directional coefficients below give all three F-matrices.
For SU(N), varying traceless matrices requires the tracefree
projection; vanishing of the full F-matrices is sufficient. We
do not infer necessity of this unprojected condition in SU(N).
The physical supersymmetric scalar potential normalization and
quantum marginality condition are independent inputs.
-/
open Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.BetaSuperpotential
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
abbrev M (ι:Type*):=Matrix ι ι ℂ
def W(q:ℂ)(X Y Z:M ι):ℂ:=trace (X*Y*Z-q •(X*Z*Y))
def FX(q:ℂ)(Y Z:M ι):M ι:=Y*Z-q •(Z*Y)
def FY(q:ℂ)(X Z:M ι):M ι:=Z*X-q •(X*Z)
def FZ(q:ℂ)(X Y:M ι):M ι:=X*Y-q •(Y*X)
def comm(A B:M ι):M ι:=A*B-B*A
def D(X Y Z:M ι):M ι:=comm X Xᴴ+comm Y Yᴴ+comm Z Zᴴ
def norm2(A:M ι):ℝ:=∑i,∑j,Complex.normSq (A i j)
def energy(q:ℂ)(X Y Z:M ι):ℝ:=norm2 (FX q Y Z)+norm2 (FY q X Z)+norm2 (FZ q X Y)+norm2 (D X Y Z)

theorem variation_X(q t:ℂ)(X Y Z H:M ι):
    W q (X+t •H) Y Z=W q X Y Z+t*trace (H*FX q Y Z):=by
  unfold W FX
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_add,trace_sub,trace_add,trace_smul,smul_eq_mul]
  rw [←Matrix.mul_assoc H Y Z,←Matrix.mul_assoc H Z Y]
  ring

theorem trace_cycle (X Y Z:M ι):trace (X*Y*Z)=trace (Y*Z*X):=by
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]

theorem variation_Y(q t:ℂ)(X Y Z H:M ι):
    W q X (Y+t •H) Z=W q X Y Z+t*trace (H*FY q X Z):=by
  unfold W FY
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_add,trace_sub,trace_add,trace_smul,smul_eq_mul]
  rw [trace_cycle X H Z,trace_cycle X Z H,trace_cycle Z H X,←Matrix.mul_assoc H Z X,←Matrix.mul_assoc H X Z]
  ring

theorem variation_Z(q t:ℂ)(X Y Z H:M ι):
    W q X Y (Z+t •H)=W q X Y Z+t*trace (H*FZ q X Y):=by
  unfold W FZ
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_add,trace_sub,trace_add,trace_smul,smul_eq_mul]
  rw [trace_cycle X Y H,trace_cycle Y H X,trace_cycle X H Y,←Matrix.mul_assoc H X Y,←Matrix.mul_assoc H Y X]
  ring

theorem norm_nonneg(A:M ι):0≤norm2 A:=by unfold norm2;exact sum_nonneg (fun i _ ↦sum_nonneg (fun j _ ↦Complex.normSq_nonneg _))
theorem norm_zero(A:M ι):norm2 A=0↔A=0:=by
  unfold norm2
  constructor
  · intro E
    ext i j
    have F:∑j,Complex.normSq (A i j)=0:=
      (sum_eq_zero_iff_of_nonneg (fun i _ ↦sum_nonneg (fun j _ ↦Complex.normSq_nonneg _))).mp E i (mem_univ _)
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ ↦Complex.normSq_nonneg _)).mp F j (mem_univ _))
  · intro E;subst A;simp

theorem zero_energy(q:ℂ)(X Y Z:M ι):
    energy q X Y Z=0↔FX q Y Z=0 ∧FY q X Z=0 ∧FZ q X Y=0 ∧D X Y Z=0:=by
  have H1:=norm_nonneg (FX q Y Z);have H2:=norm_nonneg (FY q X Z)
  have H3:=norm_nonneg (FZ q X Y);have H4:=norm_nonneg (D X Y Z)
  unfold energy
  simp only [←norm_zero]
  constructor
  · intro E;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨A,B,C,E⟩;rw [A,B,C,E];ring

#print axioms variation_X
#print axioms variation_Y
#print axioms variation_Z
#print axioms zero_energy
end AdS5CFT4.Localization.BetaSuperpotential
