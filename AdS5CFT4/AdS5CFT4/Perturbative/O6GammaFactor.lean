import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic
/-! Positive Euler-product factor inequality for vertical Gamma
ratios. No Stirling approximation or unproved Gamma asymptotic
is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Strong
open Real Finset Filter
open scoped Topology

def qFactor(x t:ℝ):ℝ:=x^2/(x^2+t^2)

theorem qFactor_nonneg(x t:ℝ):0≤qFactor x t:=by unfold qFactor;positivity

theorem qFactor_midpoint(x t:ℝ)(hx:0<x):
    qFactor x t*qFactor (x+1) t≤qFactor (x+1/2) t^2:=by
  let a:=x
  let b:=x+1/2
  let c:=x+1
  have A:0<a:=hx
  have B:0<b:=by unfold b;positivity
  have C:0<c:=by unfold c;positivity
  have H:b^2-a*c=1/4:=by unfold a b c;ring
  have K:b^4*(a^2+c^2)-2*a^2*c^2*b^2=
      b^2*((b^2-a*c)*(a^2+c^2)+a*c*(a-c)^2):=by ring
  have L:b^4-a^2*c^2=(b^2-a*c)*(b^2+a*c):=by ring
  have E:b^4*(a^2+t^2)*(c^2+t^2)-a^2*c^2*(b^2+t^2)^2=
      t^2*(b^4*(a^2+c^2)-2*a^2*c^2*b^2)+t^4*(b^4-a^2*c^2):=by ring
  have G:0≤b^4*(a^2+t^2)*(c^2+t^2)-a^2*c^2*(b^2+t^2)^2:=by
    rw [E,K,L,H]
    positivity
  change (a^2/(a^2+t^2))*(c^2/(c^2+t^2))≤(b^2/(b^2+t^2))^2
  rw [div_mul_div_comm,div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [G]

def qProduct(a t:ℝ)(N:ℕ):ℝ:=∏ j∈range N,qFactor (a+j) t

theorem qProduct_midpoint(a t:ℝ)(N:ℕ)(ha:0<a):
    qProduct a t N*qProduct (a+1) t N≤qProduct (a+1/2) t N^2:=by
  unfold qProduct
  rw [←Finset.prod_mul_distrib,←Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro j hj
    exact mul_nonneg (qFactor_nonneg _ _) (qFactor_nonneg _ _)
  · intro j hj
    simpa [add_assoc,add_left_comm,add_comm] using qFactor_midpoint (a+j) t (by positivity)

#print axioms qFactor_midpoint
#print axioms qProduct_midpoint
end AdS5CFT4.Perturbative.O6Strong
