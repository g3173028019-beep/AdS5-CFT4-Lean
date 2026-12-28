import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
/-! Constant-radius circle Kaluza–Klein connection at an actual base
normal orthonormal-frame jet. η is the diagonal pseudo-orthonormal
sign. In a circle-invariant horizontal lift of a base-normal frame,
the pointwise bracket is vertical −F_ab and the vertical vector
commutes with horizontal lifts. Derive the raised connection
from the full Koszul equation. The derivative data in the next file
retains the independent base curvature (not a flat-base shortcut). -/
noncomputable section
namespace AdS5CFT4.Moduli.CircleKK
variable {ι:Type*}
abbrev Lift(ι:Type*):=Sum ι Unit
def sg(η:ι→ℝ):Lift ι→ℝ:=Sum.elim η (fun _=>1)
def bracket(F:ι→ι→ℝ):Lift ι→Lift ι→Lift ι→ℝ
  | .inl a,.inl b,.inr _=> -F a b
  | _,_,_=>0

def gamma(η:ι→ℝ)(F:ι→ι→ℝ):Lift ι→Lift ι→Lift ι→ℝ
  | .inl a,.inl b,.inr _=> -F a b/2
  | .inl a,.inr _,.inl c=>η c*F a c/2
  | .inr _,.inl a,.inl c=>η c*F a c/2
  | _,_,_=>0

def koszulRaised(η:ι→ℝ)(F:ι→ι→ℝ)(i j k:Lift ι):ℝ:=
  sg η k/2*(sg η k*bracket F i j k-sg η i*bracket F j k i+sg η j*bracket F k i j)

theorem true_koszul(η:ι→ℝ)(F:ι→ι→ℝ)(s:∀a,(η a)^2=1)(anti:∀a b,F a b= -F b a)(i j k:Lift ι):
    koszulRaised η F i j k=gamma η F i j k:=by
  cases i <;>cases j <;>cases k <;>simp [koszulRaised,sg,bracket,gamma]
  all_goals rw [anti] <;>ring

theorem true_torsion(η:ι→ℝ)(F:ι→ι→ℝ)(anti:∀a b,F a b= -F b a)(i j k:Lift ι):
    gamma η F i j k-gamma η F j i k=bracket F i j k:=by
  cases i <;>cases j <;>cases k <;>simp [bracket,gamma]
  all_goals rw [anti] <;>ring

theorem true_metric_connection(η:ι→ℝ)(F:ι→ι→ℝ)(s:∀a,(η a)^2=1)(anti:∀a b,F a b= -F b a)(i j k:Lift ι):
    sg η k*gamma η F i j k+sg η j*gamma η F i k j=0:=by
  cases i <;>cases j <;>cases k <;>simp [gamma,sg]
  all_goals ring_nf
  all_goals simp [s]
  all_goals try ring
  all_goals rw [anti] <;>ring

section
variable [Fintype ι] [DecidableEq ι]
/-- Actual local horizontal lift of a coordinate direction on a
base chart with connection A. Vertical coordinate is normalized
to unit constant radius. -/
abbrev Chart(ι:Type*):=ι→ℝ
def coordLift(A:Chart ι→ι→ℝ)(x:Chart ι)(i:ι):Chart ι × ℝ:=
  ((fun j=>if j=i then 1 else 0),-A x i)
def partialA(A:Chart ι→ι→ℝ)(x:Chart ι)(i j:ι):ℝ:=
  deriv (fun t=>A (Function.update x i t) j) (x i)
def fieldStrength(A:Chart ι→ι→ℝ)(x:Chart ι)(i j:ι):ℝ:=partialA A x i j-partialA A x j i
/-- The horizontal lift is circle invariant, hence only the base
directional derivative contributes to its true vertical Lie bracket.
Compute the antisymmetrized derivatives of the actual coefficients. -/
theorem true_horizontal_bracket(A:Chart ι→ι→ℝ)(x:Chart ι)(i j:ι)
    (hi:DifferentiableAt ℝ (fun t=>A (Function.update x i t) j) (x i))
    (hj:DifferentiableAt ℝ (fun t=>A (Function.update x j t) i) (x j)):
    deriv (fun t=>(coordLift A (Function.update x i t) j).2) (x i)-
    deriv (fun t=>(coordLift A (Function.update x j t) i).2) (x j)= -fieldStrength A x i j:=by
  unfold coordLift fieldStrength partialA
  rw [(hi.hasDerivAt.fun_neg).deriv,(hj.hasDerivAt.fun_neg).deriv]
  ring
end
#print axioms true_koszul
#print axioms true_torsion
#print axioms true_metric_connection
#print axioms true_horizontal_bracket
end AdS5CFT4.Moduli.CircleKK
