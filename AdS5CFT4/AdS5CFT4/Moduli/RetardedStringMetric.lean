import AdS5CFT4.Moduli.D3Throat
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! # Arbitrarily accelerated external quark: Lorentzian retarded string
Start from a genuine twice-differentiated worldline in boundary proper
time and the actual near-horizon D3 throat. The moving endpoint in
static radial gauge has null time-oriented rulings, for every positive
depth, even where the coordinate proper-time vector ceases to be
timelike. No global injectivity or radiation boundary uniqueness claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.RetardedString
open Matrix Finset
open scoped BigOperators
abbrev V:=FourTangent
structure Trajectory where
  x:ℝ→V
  u:ℝ→V
  a:ℝ→V
  dx:∀s i,HasDerivAt (fun t↦x t i) (u s i) s
  du:∀s i,HasDerivAt (fun t↦u t i) (a s i) s
  proper:∀s,minkowski4 (u s) (u s)= -1
  future:∀s,0<u s 0

def pos(X:Trajectory)(s z:ℝ):V:=X.x s+z • X.u s
def timeTan(X:Trajectory)(s z:ℝ):V:=X.u s+z • X.a s
def acc2(X:Trajectory)(s:ℝ):ℝ:=minkowski4 (X.a s) (X.a s)
def f(L z:ℝ):ℝ:=L^2/z^2
theorem tangent_time(X:Trajectory)(s z:ℝ)(i:Fin 4):
    HasDerivAt (fun t↦pos X t z i) (timeTan X s z i) s:=(X.dx s i).add ((X.du s i).const_mul z)
theorem tangent_depth(X:Trajectory)(s z:ℝ)(i:Fin 4):
    HasDerivAt (fun Z↦pos X s Z i) (X.u s i) z:=by simpa [pos] using ((hasDerivAt_id z).mul_const (X.u s i)).const_add (X.x s i)
theorem boundary(X:Trajectory)(s:ℝ):pos X s 0=X.x s:=by simp [pos]
theorem symmetric(u v:V):minkowski4 u v=minkowski4 v u:=by unfold minkowski4;apply sum_congr rfl;intro i _;ring
theorem orthogonal(X:Trajectory)(s:ℝ):minkowski4 (X.u s) (X.a s)=0:=by
  have der:HasDerivAt (fun t↦minkowski4 (X.u t) (X.u t)) (2*minkowski4 (X.u s) (X.a s)) s:=by
    unfold minkowski4;rw [mul_sum];apply HasDerivAt.fun_sum;intro i _
    convert ((X.du s i).mul (X.du s i)).const_mul ((if i=0 then -1 else 1):ℝ) using 1
    · ext x;simp only [Pi.mul_apply];ring
    · ring
  have c:(fun t↦minkowski4 (X.u t) (X.u t))=fun _↦-1:=funext X.proper
  rw [c] at der
  linarith [der.unique (hasDerivAt_const s (-1:ℝ))]
theorem affine_left(u a v:V)(z:ℝ):
    minkowski4 (u+z • a) v=minkowski4 u v+z*minkowski4 a v:=by
  unfold minkowski4;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring
theorem cross_time(X:Trajectory)(s z:ℝ):minkowski4 (timeTan X s z) (X.u s)= -1:=by
  rw [timeTan,affine_left,symmetric (X.a s),orthogonal,X.proper];ring
theorem norm_time(X:Trajectory)(s z:ℝ):minkowski4 (timeTan X s z) (timeTan X s z)= -1+z^2*acc2 X s:=by
  rw [timeTan,affine_left,symmetric (X.u s),affine_left,symmetric (X.a s) (X.u s),orthogonal,X.proper,
    symmetric (X.a s),affine_left,orthogonal,acc2];ring

def plane(X:Trajectory)(s z:ℝ)(i:Fin 2):V:=![timeTan X s z,X.u s] i
def depth(i:Fin 2):ℝ:=![0,1] i
def induced(L:ℝ)(X:Trajectory)(s z:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=fun i j↦
  productThroatMetric L z (plane X s z i) (plane X s z j) (depth i) (depth j) 0 0
theorem induced_matrix(L:ℝ)(X:Trajectory)(s z:ℝ):
    induced L X s z=!![f L z*(-1+z^2*acc2 X s),-f L z; -f L z,0]:=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;> simp [induced,productThroatMetric,plane,depth,f,norm_time,cross_time,
    symmetric (X.u s) (timeTan X s z),X.proper]
theorem lorentzian{L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ):
    (induced L X s z).det= -(f L z)^2 ∧ (induced L X s z).det<0 ∧
      Real.sqrt (-(induced L X s z).det)=f L z:=by
  have e:(induced L X s z).det= -(f L z)^2:=by rw [induced_matrix,Matrix.det_fin_two_of];ring
  have h:0<f L z:=by unfold f;positivity
  rw [e];simp [h,Real.sqrt_sq h.le]
theorem retarded_null(X:Trajectory)(s z:ℝ)(L:ℝ):
    (induced L X s z) 1 1=0 ∧ 0<X.u s 0 ∧ pos X s z 0=X.x s 0+z*X.u s 0:=by
  rw [induced_matrix];exact ⟨rfl,X.future s,rfl⟩
#print axioms lorentzian
#print axioms retarded_null
end AdS5CFT4.Moduli.RetardedString
