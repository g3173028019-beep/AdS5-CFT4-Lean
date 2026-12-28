import AdS5CFT4.Perturbative.GKPLameEuclideanWave
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Exact original Euclidean transfer matrix of the finite-modulus
transverse Lamé operator; its discriminant is the trace in a genuine
independent pair of solutions. The real positive period integral yields
both reciprocal Floquet multipliers, not an assumed theta-function band. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set MeasureTheory Matrix
open scoped Topology Interval

def euFullPeriod(p:Modulus):ℝ:=2*halfPeriod p
def euPeriodAction(p:Modulus)(e:ℝ):ℝ:=euRate p e*euIntegral p e (euFullPeriod p)

theorem euProduct_full_period(p:Modulus)(e x:ℝ):
    euProduct p e (x+euFullPeriod p)=euProduct p e x:=by
  rw [euFullPeriod,show x+2*halfPeriod p=(x+halfPeriod p)+halfPeriod p by ring,euProduct_period,euProduct_period]
theorem euSlope_full_period(p:Modulus)(x:ℝ):
    euSlope p (x+euFullPeriod p)=euSlope p x:=by
  rw [euFullPeriod,show x+2*halfPeriod p=(x+halfPeriod p)+halfPeriod p by ring,euSlope_period,euSlope_period]

theorem euIntegral_full_period(p:Modulus){e:ℝ}(E:e≤0)(x:ℝ):
    euIntegral p e (x+euFullPeriod p)=euIntegral p e x+euIntegral p e (euFullPeriod p):=by
  have P:Function.Periodic (fun t=>(euProduct p e t)⁻¹) (euFullPeriod p):=
    fun t=>by change (euProduct p e (t+euFullPeriod p))⁻¹=(euProduct p e t)⁻¹;rw [euProduct_full_period]
  unfold euIntegral
  simpa only [zero_add] using P.intervalIntegral_add_eq_add 0 x (fun a b=>(euInv_cont p E).intervalIntegrable a b)

theorem euLogSlope_full_period(p:Modulus)(e a x:ℝ):
    euLogSlope p e a (x+euFullPeriod p)=euLogSlope p e a x:=by
  unfold euLogSlope
  rw [euProduct_full_period,euSlope_full_period]

theorem euWave_full_period(p:Modulus){e:ℝ}(E:e≤0)(a x:ℝ):
    euWave p e a (x+euFullPeriod p)=euWave p e a x*Real.exp (a*euIntegral p e (euFullPeriod p)):=by
  unfold euWave euLog
  rw [euProduct_full_period,euIntegral_full_period p E]
  rw [show Real.log (euProduct p e x)/2+a*(euIntegral p e x+euIntegral p e (euFullPeriod p))=
    (Real.log (euProduct p e x)/2+a*euIntegral p e x)+a*euIntegral p e (euFullPeriod p) by ring,Real.exp_add]

theorem euVelocity_full_period(p:Modulus){e:ℝ}(E:e≤0)(a x:ℝ):
    deriv (euWave p e a) (x+euFullPeriod p)=deriv (euWave p e a) x*Real.exp (a*euIntegral p e (euFullPeriod p)):=by
  rw [(euWave_jet p E a _).deriv,(euWave_jet p E a x).deriv,euWave_full_period p E,euLogSlope_full_period]
  ring

theorem euPeriodAction_pos(p:Modulus){e:ℝ}(E:e≤0):0<euPeriodAction p e:=by
  have H:0<euFullPeriod p:=by unfold euFullPeriod;positivity [half_period_pos p]
  have J:0<euIntegral p e (euFullPeriod p):=by
    unfold euIntegral
    exact intervalIntegral.integral_pos H (euInv_cont p E).continuousOn
      (fun x _=>(inv_pos.mpr (euProduct_pos p E x)).le) ⟨0,⟨le_rfl,H.le⟩,inv_pos.mpr (euProduct_pos p E 0)⟩
  exact mul_pos (euRate_pos p E) J

def euBasis(p:Modulus)(e x:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![euWave p e (euRate p e) x,euWave p e (-euRate p e) x;
    deriv (euWave p e (euRate p e)) x,deriv (euWave p e (-euRate p e)) x]
def euDiagonal(p:Modulus)(e:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![Real.exp (euPeriodAction p e),0;0,Real.exp (-euPeriodAction p e)]
def euTransfer(p:Modulus)(e:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  euBasis p e (euFullPeriod p)*(euBasis p e 0)⁻¹

theorem euBasis_det(p:Modulus){e:ℝ}(E:e≤0)(x:ℝ):(euBasis p e x).det= -2*euRate p e:=by
  unfold euBasis
  rw [Matrix.det_fin_two]
  simpa [mul_comm] using euWronskian p E (euRate p e) x

theorem euBasis_period(p:Modulus){e:ℝ}(E:e≤0):
    euBasis p e (euFullPeriod p)=euBasis p e 0*euDiagonal p e:=by
  have A(a:ℝ):euWave p e a (euFullPeriod p)=euWave p e a 0*Real.exp (a*euIntegral p e (euFullPeriod p)):=by
    simpa only [zero_add] using euWave_full_period p E a 0
  have B(a:ℝ):deriv (euWave p e a) (euFullPeriod p)=deriv (euWave p e a) 0*Real.exp (a*euIntegral p e (euFullPeriod p)):=by
    simpa only [zero_add] using euVelocity_full_period p E a 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euBasis,euDiagonal,euPeriodAction,Matrix.mul_apply,Fin.sum_univ_two,A,B,neg_mul]

theorem euTransfer_trace(p:Modulus){e:ℝ}(E:e≤0):
    Matrix.trace (euTransfer p e)=2*Real.cosh (euPeriodAction p e):=by
  have D:IsUnit (euBasis p e 0).det:=isUnit_iff_ne_zero.mpr (by rw [euBasis_det p E];linarith [euRate_pos p E])
  unfold euTransfer
  rw [euBasis_period p E,Matrix.trace_mul_comm,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ D,one_mul]
  unfold euDiagonal Matrix.trace
  simp [Fin.sum_univ_two,Real.cosh_eq]
  ring

theorem euTransfer_det(p:Modulus){e:ℝ}(E:e≤0):(euTransfer p e).det=1:=by
  have D:IsUnit (euBasis p e 0).det:=isUnit_iff_ne_zero.mpr (by rw [euBasis_det p E];linarith [euRate_pos p E])
  unfold euTransfer
  rw [Matrix.det_mul,euBasis_det p E,←euBasis_det p E (0:ℝ),mul_comm]
  exact Matrix.det_nonsing_inv_mul_det _ D

#print axioms euBasis_det
#print axioms euTransfer_trace
#print axioms euTransfer_det
end AdS5CFT4.Perturbative.GKP.Lame
