import AdS5CFT4.SUSY.HooftLineHardLowSource
/-! Independent diagonalization of the actual selected lowest
charged hard mode, with three nonzero linearly independent
vectors. The spin-one gyromagnetic term alone is not the full
supersymmetric hard Hessian. The coupled source result below
uses the original scalar and charged vector derivatives. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.HooftLine
def lowMass(i:Fin 3):ℝ:=![-1/4,3/4,15/4] i
def lowEigen(i:Fin 3):Fin 3→ℝ:=
 ![![1,1,2],![1,0,-1],![1,-3,2]] i
theorem actual_low_eigen(i:Fin 3):
 hardLow*ᵥ(lowEigen i)=(lowMass i) • lowEigen i:=by
 fin_cases i <;>ext j <;>fin_cases j <;>
 norm_num [hardLow,lowEigen,lowMass,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
def lowEigenMatrix:Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>lowEigen j i
theorem actual_low_basis:lowEigenMatrix.det= -12:=by
 rw [Matrix.det_fin_three]
 norm_num [lowEigenMatrix,lowEigen]
theorem actual_characteristic(x:ℝ):
 (hardLow-x • (1:Matrix (Fin 3) (Fin 3) ℝ)).det=
 (-1/4-x)*(3/4-x)*(15/4-x):=by
 rw [Matrix.det_fin_three]
 norm_num [hardLow,Matrix.one_apply]
 ring
theorem actual_low_scalar_mode(i:Fin 3){u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):
 scalarSource ((lowEigen i) 0) ((lowEigen i) 1) ((lowEigen i) 2) u φ=
 (lowMass i:ℂ)*scalarSeed ((lowEigen i) 0) u:=by
 rw [actual_low_scalar (lowEigen i) h k φ,actual_low_eigen i]
 change scalarSeed (lowMass i*lowEigen i 0) u=_
 unfold scalarSeed
 push_cast;ring
theorem actual_low_vector_mode(i:Fin 3){u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(j:Fin 3):
 vectorSourceH ((lowEigen i) 0) ((lowEigen i) 1) ((lowEigen i) 2) u φ j=
 (lowMass i:ℂ)*comboH ((lowEigen i) 1) ((lowEigen i) 2) u φ j:=by
 rw [actual_low_vector (lowEigen i) h k φ j,actual_low_eigen i]
 change comboH (lowMass i*lowEigen i 1) (lowMass i*lowEigen i 2) u φ j=_
 rw [comboH_split,comboH_split]
 push_cast;ring
def lowDim(i:Fin 3):ℝ:=![1/2,3/2,5/2] i
theorem actual_standard_dimension(i:Fin 3)(Δ:ℝ)(h:1/2≤Δ):
 Δ*(Δ-1)=lowMass i↔Δ=lowDim i:=by
 fin_cases i <;>norm_num [lowDim,lowMass] <;>constructor <;>intro E <;>try (subst Δ;norm_num)
 · nlinarith [sq_nonneg (Δ-1/2)]
 · nlinarith [mul_nonneg (show 0≤Δ-1/2 by linarith) (show 0≤Δ+1/2 by linarith)]
 · nlinarith [mul_nonneg (show 0≤Δ-1/2 by linarith) (show 0≤Δ+3/2 by linarith)]
#print axioms actual_low_eigen
#print axioms actual_low_basis
#print axioms actual_characteristic
#print axioms actual_low_scalar_mode
#print axioms actual_low_vector_mode
#print axioms actual_standard_dimension
end AdS5CFT4.SUSY.HooftLine
