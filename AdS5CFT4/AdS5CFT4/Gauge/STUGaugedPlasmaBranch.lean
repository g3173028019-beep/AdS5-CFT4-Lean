import AdS5CFT4.Gauge.STUGaugedPlasmaMatrix
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! Actual local branches of the rescaled regular cubic pencil,
not just formal expansion. Coefficients are real thermodynamic/
conductivity data, and the argument of the implicit theorem is
the complex gauge coupling continued near zero. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGaugedPlasma
open Complex Filter
open scoped Topology
abbrev Pars := ℂ × ℂ
def P(a b c d:ℂ)(z:Pars):ℂ:=
  z.2^3+z.1*a*z.2^2+(c+z.1^2*b)*z.2+z.1*d
def dE(a d r:ℂ):ℂ:=a*r^2+d
def dR(c r:ℂ):ℂ:=3*r^2+c
def normalized(a b c d r:ℂ)(z:Pars):ℂ:=P a b c d (z.1,r+z.2)/dR c r
def tangent(a c d r:ℂ):Pars→L[ℂ]ℂ:=
  (dE a d r/dR c r) • ContinuousLinearMap.fst ℂ ℂ ℂ+ContinuousLinearMap.snd ℂ ℂ ℂ

theorem normalized_derivative(a b c d r:ℂ)(H:dR c r≠0):
    HasStrictFDerivAt (normalized a b c d r) (tangent a c d r) (0,0):=by
  have A:=hasStrictFDerivAt_fst (𝕜:=ℂ) (p:=((0,0):Pars))
  have B:=((hasStrictFDerivAt_const (𝕜:=ℂ) r (x:=((0,0):Pars)))).add
    (hasStrictFDerivAt_snd (𝕜:=ℂ) (p:=((0,0):Pars)))
  have C:=((B.pow 3).add ((A.mul_const a).mul (B.pow 2))).add
    (((hasStrictFDerivAt_const (𝕜:=ℂ) c (x:=((0,0):Pars))).add ((A.pow 2).mul_const b)).mul B)
  have D:=(C.add (A.mul_const d)).mul_const ((dR c r)⁻¹)
  let f:Pars→ℂ:=fun z=>((r+z.2)^3+z.1*a*(r+z.2)^2+(c+z.1^2*b)*(r+z.2)+z.1*d)*(dR c r)⁻¹
  change HasStrictFDerivAt f _ (0,0) at D
  have eq:f=normalized a b c d r:=by funext z;simp [f,normalized,P,div_eq_mul_inv]
  rw [eq] at D
  apply D.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp [tangent,dE,dR]
  field_simp [show 3*r^2+c≠0 from H]
  ring

theorem genuine_local_branch(a b c d r:ℂ)(root:r^3+c*r=0)(simple:dR c r≠0):
    ∃ f:ℂ→ℂ,f 0=r ∧ HasDerivAt f (-(dE a d r/dR c r)) 0∧
      (∀ᶠ e:ℂ in 𝓝 0,P a b c d (e,f e)=0):=by
  have D:=normalized_derivative a b c d r simple
  let R:=ContinuousLinearMap.inr ℂ ℂ ℂ
  have T:(tangent a c d r).comp R=ContinuousLinearMap.id ℂ ℂ:=by
    ext z;simp [tangent,R]
  have inv:((tangent a c d r).comp R).IsInvertible:=T ▸ ⟨ContinuousLinearEquiv.refl ℂ ℂ,rfl⟩
  let g:=D.implicitFunctionOfProdDomain inv
  have J:=D.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have g0:g 0=0:=J.self_of_nhds.mp rfl
  have dg:=D.hasStrictFDerivAt_implicitFunctionOfProdDomain inv
  change HasStrictFDerivAt g (-((tangent a c d r).comp R).inverse ∘L
    ((tangent a c d r).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))) 0 at dg
  rw [T,ContinuousLinearMap.inverse_id] at dg
  have dg0:HasDerivAt g (-(dE a d r/dR c r)) 0:=by
    apply dg.hasFDerivAt.hasDerivAt.congr_deriv
    simp [tangent]
  have F0:normalized a b c d r (0,0)=0:=by simp [normalized,P,root]
  have G:Tendsto (fun e:ℂ=>(e,g e)) (𝓝 0) (𝓝 (0,0)):=
    tendsto_id.prodMk_nhds (D.tendsto_implicitFunctionOfProdDomain inv)
  refine ⟨fun e=>r+g e,by simp [g0],?_ ,?_⟩
  · exact (dg0.const_add r)
  · filter_upwards [G.eventually J] with e H
    have X:=H.mpr rfl
    rw [F0] at X
    exact (div_eq_zero_iff.mp X).resolve_right simple

#print axioms normalized_derivative
#print axioms genuine_local_branch
end AdS5CFT4.Gauge.STUGaugedPlasma
