import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! True local ordinary Taylor jets up to quadratic coefficient.
This small real calculus algebra is used only to compose the
actual replica parameter dependence and compare exact first/
second derivatives; it is not a replacement of an analytic family
by a formal truncated ring. A differentiable open neighborhood
is explicit, to justify differentiating literal first derivatives. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Filter
open scoped Topology
structure Jet2 (f:ℝ→ℝ)(a b c:ℝ):Prop where
  value : f 0=a
  first : HasDerivAt f b 0
  second : HasDerivAt (deriv f) (2*c) 0
  regular : ∀ᶠ x:ℝ in 𝓝 0,DifferentiableAt ℝ f x
namespace Jet2
theorem constant(a:ℝ):Jet2 (fun _:ℝ=>a) a 0 0:=by
  refine ⟨rfl,hasDerivAt_const _ _,?_,Eventually.of_forall (fun x=>(hasDerivAt_const x a).differentiableAt)⟩
  have E:(deriv (fun _:ℝ=>a))=(fun _:ℝ=>0):=by funext x;simp
  rw [E,mul_zero]
  exact hasDerivAt_const (0:ℝ) (0:ℝ)
theorem idJet:Jet2 (fun x:ℝ=>x) 0 1 0:=by
  refine ⟨rfl,hasDerivAt_id 0,?_,Eventually.of_forall (fun x=>(hasDerivAt_id x).differentiableAt)⟩
  have E:(deriv fun x:ℝ=>x)=fun _=>1:=by funext x;exact (hasDerivAt_id x).deriv
  rw [E,mul_zero]
  exact hasDerivAt_const _ _
theorem add {f g:ℝ→ℝ}{a b c d e k:ℝ}(F:Jet2 f a b c)(G:Jet2 g d e k):
    Jet2 (fun x=>f x+g x) (a+d) (b+e) (c+k):=by
  refine ⟨by rw [F.value,G.value],F.first.add G.first,?_,?_⟩
  · have J:HasDerivAt (fun x=>deriv f x+deriv g x) (2*(c+k)) 0:=
      (F.second.add G.second).congr_deriv (by ring)
    apply J.congr_of_eventuallyEq
    filter_upwards [F.regular,G.regular] with x hf hg
    exact (hf.hasDerivAt.add hg.hasDerivAt).deriv
  · filter_upwards [F.regular,G.regular] with x hf hg
    exact hf.add hg
theorem neg {f:ℝ→ℝ}{a b c:ℝ}(F:Jet2 f a b c):Jet2 (fun x=> -f x) (-a) (-b) (-c):=by
  refine ⟨by rw [F.value],F.first.neg,?_,?_⟩
  · have J:HasDerivAt (fun x=> -deriv f x) (2*(-c)) 0:=
      F.second.neg.congr_deriv (by ring)
    apply J.congr_of_eventuallyEq
    filter_upwards [F.regular] with x hf
    exact hf.hasDerivAt.neg.deriv
  · filter_upwards [F.regular] with x hf
    exact hf.neg
theorem sub {f g:ℝ→ℝ}{a b c d e k:ℝ}(F:Jet2 f a b c)(G:Jet2 g d e k):
    Jet2 (fun x=>f x-g x) (a-d) (b-e) (c-k):=by simpa [sub_eq_add_neg] using F.add G.neg
theorem mul {f g:ℝ→ℝ}{a b c d e k:ℝ}(F:Jet2 f a b c)(G:Jet2 g d e k):
    Jet2 (fun x=>f x*g x) (a*d) (b*d+a*e) (c*d+b*e+a*k):=by
  refine ⟨by rw [F.value,G.value],?_,?_,?_⟩
  · have J:=F.first.mul G.first
    rw [F.value,G.value] at J
    exact J
  · have H:=(F.second.mul G.first).add (F.first.mul G.second)
    have E:HasDerivAt (fun x=>deriv f x*g x+f x*deriv g x) (2*(c*d+b*e+a*k)) 0:=by
      apply H.congr_deriv
      rw [F.value,G.value,F.first.deriv,G.first.deriv]
      ring
    apply E.congr_of_eventuallyEq
    filter_upwards [F.regular,G.regular] with x hf hg
    exact (hf.hasDerivAt.mul hg.hasDerivAt).deriv
  · filter_upwards [F.regular,G.regular] with x hf hg
    exact hf.mul hg
theorem smul {f:ℝ→ℝ}{a b c:ℝ}(F:Jet2 f a b c)(k:ℝ):
    Jet2 (fun x=>k*f x) (k*a) (k*b) (k*c):=by
  convert (constant k).mul F using 1 <;>ring
theorem sq {f:ℝ→ℝ}{a b c:ℝ}(F:Jet2 f a b c):
    Jet2 (fun x=>f x^2) (a^2) (2*a*b) (b^2+2*a*c):=by
  convert F.mul F using 1 <;>first | funext x;ring | ring
theorem polynomial(a b c:ℝ):Jet2 (fun x=>a+b*x+c*x^2) a b c:=by
  convert ((constant a).add (idJet.smul b)).add (idJet.sq.smul c) using 1 <;>ring
end Jet2
#print axioms Jet2.mul
#print axioms Jet2.polynomial
end AdS5CFT4.Gauge.RenyiDisplacement
