import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
/-! Coupling conventions for the physical semicircle solution. See arXiv:0804.2907v1. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Real
def couplingBPS(ψ k θ:ℝ→ℝ):Prop:=∀x,
 deriv θ x+16*π^2*k x*deriv ψ x=0∧
 deriv k x*Real.sin (2*ψ x)-2*k x*deriv ψ x*Real.cos (2*ψ x)=0
lemma sin_double_deriv(ψ:ℝ→ℝ)(hψ:Differentiable ℝ ψ)(x:ℝ):
 HasDerivAt (fun y=>sin (2*ψ y)) (cos (2*ψ x)*(2*deriv ψ x)) x:=by
 simpa [Function.comp_def] using (Real.hasDerivAt_sin (2*ψ x)).comp x ((hψ x).hasDerivAt.const_mul 2)
lemma cos_double_deriv(ψ:ℝ→ℝ)(hψ:Differentiable ℝ ψ)(x:ℝ):
 HasDerivAt (fun y=>cos (2*ψ y)) (-sin (2*ψ x)*(2*deriv ψ x)) x:=by
 simpa [Function.comp_def] using (Real.hasDerivAt_cos (2*ψ x)).comp x ((hψ x).hasDerivAt.const_mul 2)
theorem actual_semicircle_solution(ψ k θ:ℝ→ℝ)
 (hψ:Differentiable ℝ ψ)(hk:Differentiable ℝ k)(ht:Differentiable ℝ θ)
 (pos:∀x,0<k x)(hs:∀x,0<sin (2*ψ x)) (H:couplingBPS ψ k θ):
 ∃D a:ℝ,0<D∧(∀x,k x=D*sin (2*ψ x))∧(∀x,θ x=2*π*a+8*π^2*D*cos (2*ψ x)):=by
 let D:=k 0/sin (2*ψ 0)
 have DH:0<D:=div_pos (pos 0) (hs 0)
 have hd(x:ℝ):HasDerivAt (fun y=>k y/sin (2*ψ y)) 0 x:=by
  have T:=(hk x).hasDerivAt.div (sin_double_deriv ψ hψ x) (hs x).ne'
  convert T using 1
  symm
  apply div_eq_zero_iff.mpr
  left
  linear_combination (H x).2
 have constantD(x:ℝ):k x/sin (2*ψ x)=D:=
  is_const_of_deriv_eq_zero (fun y=>(hd y).differentiableAt) (fun y=>(hd y).deriv) x 0
 have kd(x:ℝ):k x=D*sin (2*ψ x):=(div_eq_iff (hs x).ne').mp (constantD x)
 let a:=(θ 0-8*π^2*D*cos (2*ψ 0))/(2*π)
 have hC (x:ℝ):HasDerivAt (fun y=>θ y-8*π^2*D*cos (2*ψ y)) 0 x:=by
  have E:=(ht x).hasDerivAt.sub ((cos_double_deriv ψ hψ x).const_mul (8*π^2*D))
  convert E using 1
  symm
  have T:=(H x).1
  rw [kd] at T
  linear_combination T
 have constθ(x:ℝ):θ x-8*π^2*D*cos (2*ψ x)=θ 0-8*π^2*D*cos (2*ψ 0):=
  is_const_of_deriv_eq_zero (fun y=>(hC y).differentiableAt) (fun y=>(hC y).deriv) x 0
 refine ⟨D,a,DH,kd,?_⟩
 intro x
 have E:2*π*a=θ 0-8*π^2*D*cos (2*ψ 0):=by
   dsimp [a];field_simp [Real.pi_ne_zero]
 rw [E]
 linarith [constθ x]
theorem actual_semicircle_satisfies(ψ:ℝ→ℝ)(hψ:Differentiable ℝ ψ)(D a:ℝ):
 couplingBPS ψ (fun x=>D*sin (2*ψ x)) (fun x=>2*π*a+8*π^2*D*cos (2*ψ x)):=by
 intro x
 rw [((sin_double_deriv ψ hψ x).const_mul D).deriv,
  (((cos_double_deriv ψ hψ x).const_mul (8*π^2*D)).const_add (2*π*a)).deriv]
 constructor <;>ring
/-- τ convention of (2.73), and of the standard D3/SYM dictionary. -/
def physicalTau(k θ:ℝ):ℂ:=(θ/(2*π):ℝ)+(4*π*k:ℝ)*Complex.I
lemma physical_arc(D a ψ:ℝ):
 physicalTau (D*sin (2*ψ)) (2*π*a+8*π^2*D*cos (2*ψ))=
  (a:ℂ)+(4*π*D:ℝ)*((cos (2*ψ):ℝ)+(sin (2*ψ):ℝ)*Complex.I):=by
 unfold physicalTau
 push_cast
 field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;>ring
 
def alternateTau(k θ:ℝ):ℂ:=(θ/(2*π):ℝ)+(2*π*k:ℝ)*Complex.I
theorem normalizations_distinct(k θ:ℝ)(h:0<k):alternateTau k θ≠physicalTau k θ:=by
 intro E
 have J:=congrArg Complex.im E
 simp [alternateTau,physicalTau,Complex.mul_im] at J
 nlinarith [Real.pi_pos,mul_pos Real.pi_pos h]
#print axioms actual_semicircle_solution
#print axioms actual_semicircle_satisfies
#print axioms physical_arc
#print axioms normalizations_distinct
end AdS5CFT4.SUSY.IIBSpin.Janus
