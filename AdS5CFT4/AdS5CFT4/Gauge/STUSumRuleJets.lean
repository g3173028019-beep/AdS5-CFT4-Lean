import AdS5CFT4.Gauge.RenyiDisplacementReplica
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Extend the already checked ordinary real second-order Taylor
jet calculus only by real powers of a positive unit-valued
function. No formal power series is substituted for real
derivatives; near-base differentiability/nonzero is explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement.Jet2
open Real Filter Set
open scoped Topology
theorem unitPower {f:ℝ→ℝ}{b c:ℝ}(F:Jet2 f 1 b c)(p:ℝ):
    Jet2 (fun x=>f x^p) 1 (p*b) (p*c+p*(p-1)*b^2/2):=by
  have N:f 0≠0:=by rw [F.value];norm_num
  have C:∀ᶠ x:ℝ in 𝓝 0,f x≠0:=F.first.continuousAt.eventually (isOpen_ne.mem_nhds N)
  have J:=F.first.rpow_const (p:=p) (Or.inl N)
  have K:=F.first.rpow_const (p:=p-1) (Or.inl N)
  refine ⟨by rw [F.value,one_rpow],?_,?_,?_⟩
  · convert J using 1
    rw [F.value,one_rpow];ring
  · have E:HasDerivAt (fun x=>p*f x^(p-1)*deriv f x) (2*(p*c+p*(p-1)*b^2/2)) 0:=by
      apply (((K.const_mul p).mul F.second)).congr_deriv
      rw [F.value,F.first.deriv]
      simp [one_rpow]
      ring
    apply E.congr_of_eventuallyEq
    filter_upwards [F.regular,C] with x hx hn
    rw [(hx.hasDerivAt.rpow_const (p:=p) (Or.inl hn)).deriv]
    ring
  · filter_upwards [F.regular,C] with x hx hn
    exact (hx.hasDerivAt.rpow_const (p:=p) (Or.inl hn)).differentiableAt
theorem unitReciprocal {f:ℝ→ℝ}{b c:ℝ}(F:Jet2 f 1 b c):
    Jet2 (fun x=>(f x)⁻¹) 1 (-b) (b^2-c):=by
  convert F.reciprocal one_ne_zero using 1 <;>norm_num
theorem unitDivide {f g:ℝ→ℝ}{b c d e:ℝ}(F:Jet2 f 1 b c)(G:Jet2 g 1 d e):
    Jet2 (fun x=>f x/g x) 1 (b-d) (c-b*d+d^2-e):=by
  convert F.mul G.unitReciprocal using 1 <;>first | funext x;rw [div_eq_mul_inv] | ring
#print axioms unitPower
#print axioms unitDivide
end AdS5CFT4.Gauge.RenyiDisplacement.Jet2
