import AdS5CFT4.SUSY.RadialDuhamelSpectralFrame
import AdS5CFT4.SUSY.RadialDuhamelDividedDifference
import Mathlib.Analysis.Normed.Operator.Mul
/-! The literal two-sided matrix insertion in the actual
Hermitian spectral frame, with continuous linear evaluation
commuting with the Bochner interval integral. This yields
the smooth divided-difference kernel at coincident physical
energies, not a singular spectral perturbation formula. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix FiniteSchur MeasureTheory intervalIntegral
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_rotated_kernel_entry(H:HMat I)(h:H.IsHermitian)(C:HMat I)(τ s:ℝ)(i j:Option I):
    spectralRotate H h (kernel (-τ • H) C (-τ • H) s) i j=
      spectralRotate H h C i j*
        (Real.exp (-τ*((1-s)*h.eigenvalues i+s*h.eigenvalues j)):ℂ):=by
  unfold kernel
  rw [actual_rotate_mul,actual_rotate_mul,smul_smul,smul_smul]
  have L:=actual_rotate_radial_exp H h ((1-s)*(-τ))
  have R:=actual_rotate_radial_exp H h (s*(-τ))
  let D1:=diagonal (fun k=>(Real.exp (((1-s)*(-τ))*h.eigenvalues k):ℂ))
  let D2:=diagonal (fun k=>(Real.exp ((s*(-τ))*h.eigenvalues k):ℂ))
  calc
    _=(D1*spectralRotate H h C*D2) i j:=
      congrArg (fun Q:HMat I=>Q i j) (congrArg₂ (fun X Y:HMat I=>X*spectralRotate H h C*Y) L R)
    _=spectralRotate H h C i j*((Real.exp (((1-s)* -τ)*h.eigenvalues i):ℂ)*
        (Real.exp ((s* -τ)*h.eigenvalues j):ℂ)):=by
      unfold D1 D2
      simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
      ring
    _=_:=by
      rw [←Complex.ofReal_mul,←Real.exp_add]
      congr 2
      ring

def matrixEntryCLM(i j:Option I):HMat I→L[ℝ]ℂ where
  toLinearMap:={
    toFun:=fun Q=>Q i j
    map_add':=by intro Q R;rfl
    map_smul':=by intro r Q;rfl}
  cont:=continuous_apply_apply i j

def rotatedEntryCLM(H:HMat I)(h:H.IsHermitian)(i j:Option I):HMat I→L[ℝ]ℂ:=
  (matrixEntryCLM i j).comp
    (ContinuousLinearMap.mulLeftRight ℝ (HMat I) (star (h.eigenvectorUnitary:HMat I)) h.eigenvectorUnitary)

lemma rotatedEntryCLM_read(H:HMat I)(h:H.IsHermitian)(i j:Option I)(Q:HMat I):
    rotatedEntryCLM H h i j Q=spectralRotate H h Q i j:=by
  rfl

theorem actual_rotated_insert_entry(H:HMat I)(h:H.IsHermitian)(C:HMat I)(τ:ℝ)(i j:Option I):
    spectralRotate H h (insert (-τ • H) C (-τ • H)) i j=
      spectralRotate H h C i j*
        ((show ℝ from ∫s in (0:ℝ)..1,Real.exp (-τ*((1-s)*h.eigenvalues i+s*h.eigenvalues j))):ℂ):=by
  let L:=rotatedEntryCLM H h i j
  change spectralRotate H h (∫s in (0:ℝ)..1,kernel (-τ • H) C (-τ • H) s) i j=_
  calc
    _=L (∫s in (0:ℝ)..1,kernel (-τ • H) C (-τ • H) s):=(rotatedEntryCLM_read _ _ _ _ _).symm
    _=∫s in (0:ℝ)..1,L (kernel (-τ • H) C (-τ • H) s):=
      (L.intervalIntegral_comp_comm ((kernel_continuous (-τ • H) C (-τ • H)).intervalIntegrable 0 1)).symm
    _=spectralRotate H h C i j*
        (∫s in (0:ℝ)..1,(Real.exp (-τ*((1-s)*h.eigenvalues i+s*h.eigenvalues j)):ℂ)):=by
      simp_rw [L,rotatedEntryCLM_read,actual_rotated_kernel_entry]
      rw [intervalIntegral.integral_const_mul]
    _=_:=by
      have B:Continuous (fun s:ℝ=>Real.exp (-τ*((1-s)*h.eigenvalues i+s*h.eigenvalues j))):=by fun_prop
      have F:=Complex.ofRealCLM.intervalIntegral_comp_comm (B.intervalIntegrable (μ:=volume) 0 1)
      simp only [Complex.ofRealCLM_apply] at F
      rw [F]

theorem actual_rotated_physical_derivative(H:HMat I)(h:H.IsHermitian)(C:HMat I)(τ:ℝ)(i j:Option I):
    spectralRotate H h ((2*Real.pi^2*τ:ℝ) • insert (-τ • H) C (-τ • H)) i j=
      (2*Real.pi^2:ℝ)*spectralRotate H h C i j*
        (transitionKernel τ (h.eigenvalues i) (h.eigenvalues j):ℂ):=by
  rw [actual_rotate_smul,Matrix.smul_apply]
  have Q:=actual_rotated_insert_entry H h C τ i j
  change (2*Real.pi^2*τ:ℝ) • spectralRotate H h (insert (-τ • H) C (-τ • H)) i j=_
  erw [Q]
  unfold transitionKernel
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

#print axioms actual_rotated_kernel_entry
#print axioms actual_rotated_physical_derivative
end AdS5CFT4.SUSY.RadialDuhamel
