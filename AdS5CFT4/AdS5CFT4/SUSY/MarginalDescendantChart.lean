import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
/-! Actual Euclidean four-coordinate differential operators used
to read radial scalar-primary P² descendants from separated
two- and three-point functions. The shared quadratic form is
A+Σ_i(s x_i²−2 b_i x_i), with |b|²=s A for the conformal kernels. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real Finset Filter
open scoped Topology BigOperators

abbrev Point:=Fin 4→ℝ
def partDeriv(i:Fin 4)(f:Point→ℝ)(x:Point):ℝ:=
 deriv (fun t:ℝ=>f (Function.update x i t)) (x i)
def laplace(f:Point→ℝ)(x:Point):ℝ:=∑i:Fin 4,partDeriv i (partDeriv i f) x
def lapIter:ℕ→(Point→ℝ)→Point→ℝ
 | 0,f=>f
 | n+1,f=>laplace (lapIter n f)

def dotSq(x:Point):ℝ:=∑i:Fin 4,(x i)^2
def quad(A s:ℝ)(b x:Point):ℝ:=A+∑i:Fin 4,(s*(x i)^2-2*b i*x i)
def lin(s:ℝ)(b x:Point)(i:Fin 4):ℝ:=s*x i-b i

theorem actual_quad_update(A s:ℝ)(b x:Point)(i:Fin 4)(t:ℝ):
 quad A s b (Function.update x i t)=
 quad A s b x+s*(t^2-(x i)^2)-2*b i*(t-x i):=by
 fin_cases i <;>simp [quad,Fin.sum_univ_succ,Function.update] <;>ring
theorem actual_quad_deriv(A s:ℝ)(b x:Point)(i:Fin 4):
 HasDerivAt (fun t:ℝ=>quad A s b (Function.update x i t)) (2*lin s b x i) (x i):=by
 simp_rw [actual_quad_update]
 have T:=((hasDerivAt_id' (x i)).pow 2).sub_const ((x i)^2)
 have H:=((T.const_mul s).const_add (quad A s b x)).sub
     (((hasDerivAt_id' (x i)).sub_const (x i)).const_mul (2*b i))
 convert H using 1
 unfold lin
 norm_num
 ring
lemma actual_quad_update_cont(A s:ℝ)(b x:Point)(i:Fin 4):
 Continuous (fun t:ℝ=>quad A s b (Function.update x i t)):=by
 simp_rw [actual_quad_update]
 fun_prop
lemma actual_quad_update_pos{A s:ℝ}{b x:Point}(i:Fin 4)(H:0<quad A s b x):
 ∀ᶠ t in 𝓝 (x i),0<quad A s b (Function.update x i t):=by
  have C:ContinuousAt (fun t:ℝ=>quad A s b (Function.update x i t)) (x i):=
   (actual_quad_update_cont A s b x i).continuousAt
  have P:0<quad A s b (Function.update x i (x i)):=by simpa [Function.update_eq_self] using H
  exact C.tendsto.eventually (Ioi_mem_nhds P)
lemma quad_update_self(A s:ℝ)(b x:Point)(i:Fin 4):
 quad A s b (Function.update x i (x i))=quad A s b x:=by rw [Function.update_eq_self]
theorem actual_quad_gradient_square(A s:ℝ)(b x:Point)(H:dotSq b=s*A):
 (∑i:Fin 4,lin s b x i^2)=s*quad A s b x:=by
 unfold dotSq at H
 unfold lin quad
 rw [mul_add,Finset.mul_sum]
 calc
  _=∑i:Fin 4,(s*(s*(x i)^2-2*b i*x i)+(b i)^2):=by
     apply sum_congr rfl;intro i hi;ring
  _=_:=by rw [sum_add_distrib,H];ring
lemma actual_quad_at_zero(A s:ℝ)(b:Point):quad A s b 0=A:=by
 unfold quad
 simp
lemma actual_quad_at_unit(x:Point)(hx:dotSq x=1):quad 1 1 x 0=1:=actual_quad_at_zero _ _ _

#print axioms actual_quad_deriv
#print axioms actual_quad_gradient_square
end AdS5CFT4.SUSY.MarginalDescendant
