import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Explicit geodesic bit-thread coordinate for a sphere in
the actual static AdS5 spatial slice H4. Coordinates
X₀=z>0, X₁..X₃ boundary spatial; metric L²/z² δ.
Primary comparison Agón–de Boer–Pedraza arXiv:1811.08879. -/
noncomputable section
namespace AdS5CFT4.Gauge.BitThread
open Real Matrix Finset
open scoped BigOperators
abbrev Ix:=Fin 4
abbrev X4:=Ix→ℝ

def r2(X:X4):ℝ:=X 1^2+X 2^2+X 3^2
def u(R:ℝ)(X:X4):ℝ:=(r2 X+(X 0)^2-R^2)/(2*R*X 0)
def u1(R:ℝ)(X:X4)(i:Ix):ℝ:=if i=0 then ((X 0)^2-r2 X+R^2)/(2*R*(X 0)^2) else X i/(R*X 0)
def u2(R:ℝ)(X:X4)(i:Ix):ℝ:=if i=0 then (r2 X-R^2)/(R*(X 0)^3) else 1/(R*X 0)
def metric(L z:ℝ):Matrix Ix Ix ℝ:=diagonal (fun _=>L^2/z^2)
def invMetric(L z:ℝ):Matrix Ix Ix ℝ:=diagonal (fun _=>z^2/L^2)
def volume(L z:ℝ):ℝ:=L^4/z^4
def grad(L R:ℝ)(X:X4)(i:Ix):ℝ:=∑j:Ix,invMetric L (X 0) i j*u1 R X j
def normSq(L z:ℝ)(V:X4):ℝ:=∑i:Ix,∑j:Ix,metric L z i j*V i*V j

theorem actual_inverse {L z:ℝ}(Lp:0<L)(zp:0<z):
    metric L z*invMetric L z=1:=by
  rw [metric,invMetric,diagonal_mul_diagonal,←diagonal_one]
  congr 1
  funext i
  field_simp [Lp.ne',zp.ne']

theorem actual_volume {L z:ℝ}(Lp:0<L)(zp:0<z):
    sqrt ((metric L z).det)=volume L z:=by
  rw [metric,det_diagonal]
  norm_num [Fin.prod_univ_succ]
  rw [show (L^2)^4/(z^2)^4=(L^4/z^4)^2 by ring,sqrt_sq (by positivity)]
  rfl

theorem actual_grad(L R:ℝ)(X:X4)(i:Ix):grad L R X i=(X 0)^2/L^2*u1 R X i:=by
  unfold grad
  simp only [invMetric,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem actual_norm(L z:ℝ)(V:X4):normSq L z V=L^2/z^2*(∑i:Ix,V i^2):=by
  unfold normSq
  simp only [metric,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem grad_eikonal {L R:ℝ}(Lp:0<L)(Rp:0<R)(X:X4)(zp:0<X 0):
    (X 0)^2*(∑i:Ix,(u1 R X i)^2)=1+(u R X)^2:=by
  norm_num [u,u1,Fin.sum_univ_succ,r2]
  field_simp [Rp.ne',zp.ne'] <;>ring

theorem lap_identity {R:ℝ}(Rp:0<R)(X:X4)(zp:0<X 0):
    (X 0)^2*(∑i:Ix,u2 R X i)-2*X 0*u1 R X 0=4*u R X:=by
  norm_num [u,u1,u2,Fin.sum_univ_succ,r2]
  field_simp [Rp.ne',zp.ne'] <;>ring

theorem actual_grad_norm {L R:ℝ}(Lp:0<L)(Rp:0<R)(X:X4)(zp:0<X 0):
    normSq L (X 0) (grad L R X)=(1+(u R X)^2)/L^2:=by
  rw [actual_norm]
  simp_rw [actual_grad,mul_pow,←Finset.mul_sum]
  have V:=grad_eikonal (L:=L) Lp Rp X zp
  field_simp [Lp.ne',zp.ne']
  linear_combination V

#print axioms actual_inverse
#print axioms actual_volume
#print axioms grad_eikonal
#print axioms lap_identity
#print axioms actual_grad_norm
end AdS5CFT4.Gauge.BitThread
