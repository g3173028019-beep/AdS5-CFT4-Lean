import AdS5CFT4.Protected.UpliftScalarGradient
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Real second variation along every multiplicative scalar exponential
We differentiate the actual V(T exp(tX)) twice. These are not Hessians
of the ambient additive coordinates T+tX: the second acceleration term
T X² matters on the constrained scalar manifold. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open BigOperators Matrix NormedSpace
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
def traceCL:Mat→L[ℝ]ℝ:=(Matrix.traceLinearMap Axis ℝ ℝ).toContinuousLinearMap
lemma trDeriv {A:ℝ→Mat} {B:Mat} {s:ℝ} (h:HasDerivAt A B s):
    HasDerivAt (fun x=>(A x).trace) B.trace s:=traceCL.hasFDerivAt.comp_hasDerivAt s h
def geodesic (T X:Mat) (t:ℝ):Mat:=T*exp (t • X)
lemma geodesic_deriv (T X:Mat) (t:ℝ):HasDerivAt (geodesic T X) (geodesic T X t*X) t:=by
  have h:=(hasDerivAt_exp_smul_const X t).const_mul T
  change HasDerivAt (fun s:ℝ=>T*exp (s • X)) ((T*exp (t • X))*X) t
  rw [Matrix.mul_assoc];exact h
lemma velocity_deriv (T X:Mat) (s:ℝ):HasDerivAt (fun t=>geodesic T X t*X) (geodesic T X s*X*X) s:=
  (geodesic_deriv T X s).mul_const X
def firstForce (T D:Mat):ℝ:=(D*T+T*D).trace-T.trace*D.trace
lemma force_deriv {A:ℝ→Mat} {B:Mat} {s:ℝ} (h:HasDerivAt A B s):
    HasDerivAt (fun x=>potential (A x)) (firstForce (A s) B) s:=by
  have t:=trDeriv h
  convert (trDeriv (h.mul h)).sub ((t.pow 2).div_const 2) using 1 <;> first | rfl | dsimp [potential,firstForce];ring
lemma gauge_hessian (T X:Mat):
    HasDerivAt (deriv (fun t=>potential (geodesic T X t)))
      (((T*X*X)*T+(T*X)*(T*X)+((T*X)*(T*X)+T*(T*X*X))).trace-
       ((T*X).trace^2+T.trace*(T*X*X).trace)) 0:=by
  have f:deriv (fun t=>potential (geodesic T X t))=
      fun t=>firstForce (geodesic T X t) (geodesic T X t*X):=
    funext (fun t=>(force_deriv (geodesic_deriv T X t)).deriv)
  rw [f];unfold firstForce
  have a:=geodesic_deriv T X 0;have b:=velocity_deriv T X 0
  have h:=(trDeriv ((b.mul a).add (a.mul b))).sub ((trDeriv a).mul (trDeriv b))
  convert h using 1
  simp only [geodesic,zero_smul,exp_zero,mul_one,pow_two]
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.gauge_hessian
