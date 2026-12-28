import AdS5CFT4.Moduli.EqualSpinKerrHorizon
import Mathlib.LinearAlgebra.Matrix.Block
/-! Literal metric matrix and inverse in the physical equal-spin
corotating sphere frame (time, x, Hopf fiber, two horizontals).
It is a triangular pullback of the diagonal metric. The determinant
and radial divergence coefficient are computed from the original
components; the angular and time-frequency readouts are independent
of the desired superradiant horizon flux. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open Matrix Finset Real
open scoped Matrix BigOperators
abbrev Mat:=Matrix (Fin 5) (Fin 5) ℝ

def twist(L u w x:ℝ):Mat:=
  !![1,0,0,0,0; 0,1,0,0,0; -dragging u w x/L,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1]
def untwist(L u w x:ℝ):Mat:=
  !![1,0,0,0,0; 0,1,0,0,0; dragging u w x/L,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1]
def signature(L u w x:ℝ):Fin 5→ℝ:=![
  -lapse u w x/squashing u w x,L^2/(4*x*lapse u w x),
  L^2*x*squashing u w x,L^2*x,L^2*x]
def metricMatrix(L u w x:ℝ):Mat:=(twist L u w x)ᵀ*diagonal (signature L u w x)*twist L u w x
def inverseMatrix(L u w x:ℝ):Mat:=untwist L u w x*diagonal (fun i=>(signature L u w x i)⁻¹)*(untwist L u w x)ᵀ

theorem twist_inverse(L u w x:ℝ):
    twist L u w x*untwist L u w x=1 ∧ untwist L u w x*twist L u w x=1:=by
  constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    simp [twist,untwist,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring
def unitVector(i:Fin 5):Fin 5→ℝ:=fun j=>if j=i then 1 else 0
theorem actual_frame_matrix(L u w x:ℝ)(i j:Fin 5):
    metricMatrix L u w x i j=frameMetric L u w x (unitVector i) (unitVector j):=by
  fin_cases i <;>fin_cases j <;>
    simp [metricMatrix,twist,signature,frameMetric,unitVector,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_succ] <;>ring
lemma twist_det(L u w x:ℝ):(twist L u w x).det=1:=by
  rw [Matrix.det_of_isLowerTriangular (twist L u w x)]
  · simp [twist,Fin.prod_univ_succ]
  · intro i j hij
    change i<j at hij
    fin_cases i <;>fin_cases j <;>simp_all [twist,Matrix.single_apply]

lemma signature_ne {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)(i:Fin 5):
    signature L u w x i≠0:=by
  have xp:=lt_trans up hx
  have hp:=squashing_positive up d (x:=x)
  have fp:=exterior_positive up d hx
  fin_cases i <;>simp [signature,hp.ne',fp.ne',lp.ne',xp.ne']

theorem true_inverse {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x):
    metricMatrix L u w x*inverseMatrix L u w x=1:=by
  let P:=twist L u w x
  let W:=untwist L u w x
  let D:=diagonal (signature L u w x)
  let E:=diagonal (fun i=>(signature L u w x i)⁻¹)
  have A:P*W=1:=(twist_inverse L u w x).1
  have B:W*P=1:=(twist_inverse L u w x).2
  have C:D*E=1:=by
    dsimp [D,E]
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j
      simp [signature_ne lp up d hx i]
    · simp [h]
  change (Pᵀ*D*P)*(W*E*Wᵀ)=1
  calc
    _=Pᵀ*D*(P*W)*E*Wᵀ:=by noncomm_ring
    _=Pᵀ*Wᵀ:=by rw [A,mul_one,Matrix.mul_assoc Pᵀ D E,C,mul_one]
    _=(W*P)ᵀ:=by rw [transpose_mul]
    _=1:=by rw [B,transpose_one]

theorem determinant_actual {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x):
    (metricMatrix L u w x).det= -(L^8*x^2/4):=by
  unfold metricMatrix
  rw [det_mul,det_mul,det_transpose,twist_det,det_diagonal]
  simp [signature,Fin.prod_univ_succ]
  have xp:=lt_trans up hx
  have hp:=squashing_positive up d (x:=x)
  have fp:=exterior_positive up d hx
  field_simp [xp.ne',hp.ne',fp.ne']
  <;>ring
def volumeDensity(L x:ℝ):ℝ:=L^4*x/2

theorem actual_volume {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x):
    sqrt (-(metricMatrix L u w x).det)=volumeDensity L x:=by
  rw [determinant_actual lp up d hx,neg_neg]
  have xp:=lt_trans up hx
  unfold volumeDensity
  rw [show L^8*x^2/4=(L^4*x/2)^2 by ring,sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]

theorem inverse_radial {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x):
    inverseMatrix L u w x 1 1=4*x*lapse u w x/L^2:=by
  simp [inverseMatrix,untwist,signature,Matrix.mul_apply,Matrix.transpose_apply,Matrix.vecMul_diagonal,
    Fin.sum_univ_succ]
theorem actual_radial_current_weight {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x):
    volumeDensity L x*inverseMatrix L u w x 1 1=2*L^2*x^2*lapse u w x:=by
  rw [inverse_radial lp up d hx]
  unfold volumeDensity
  field_simp [lp.ne']
  <;>ring

def phaseCovector(L ω q:ℝ):Fin 5→ℝ:=![-ω/L,0,q,0,0]
theorem actual_phase_norm {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)(ω q:ℝ):
    (∑i:Fin 5,∑j:Fin 5,phaseCovector L ω q i*inverseMatrix L u w x i j*phaseCovector L ω q j)=
      (-squashing u w x/lapse u w x*(ω-dragging u w x*q)^2+q^2/(x*squashing u w x))/L^2:=by
  simp [phaseCovector,inverseMatrix,untwist,signature,Matrix.mul_apply,Matrix.transpose_apply,Matrix.vecMul_diagonal,
    Fin.sum_univ_succ]
  have xp:=lt_trans up hx
  field_simp [lp.ne',xp.ne',(exterior_positive up d hx).ne',(squashing_positive up d (x:=x)).ne']
  <;>ring

#print axioms actual_frame_matrix
#print axioms true_inverse
#print axioms actual_volume
#print axioms actual_radial_current_weight
#print axioms actual_phase_norm
end AdS5CFT4.Moduli.EqualSpin
