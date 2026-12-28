import AdS5CFT4.Moduli.LLMBargmannProbeCovariance
/-! Actual expectation algebra for affine readouts, retaining
literal normalized Slater weight and actual L1 conditions. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open MeasureTheory Finset
open scoped BigOperators
def good{N:ℕ}(u:Fin N→ℕ)(F:(Fin N→ℂ)→ℂ):Prop:=
 Integrable (fun x=>weight u x*F x) (ensemble (Fin N))
lemma good_const{N:ℕ}(u:Fin N→ℕ)(c:ℂ):good u (fun _=>c):=by
 have E:=actual_weight_inserted_int u (fun _ _=>1) (fun _=>const_admissible u 1)
 have W:Integrable (weight u) (ensemble (Fin N)):=by simpa using E
 exact W.mul_const c
lemma good_add{N:ℕ}{u:Fin N→ℕ}{F G:(Fin N→ℂ)→ℂ}(hF:good u F)(hG:good u G):
 good u (fun x=>F x+G x):=by
 unfold good
 simp_rw [mul_add]
 exact hF.add hG
lemma good_mul{N:ℕ}{u:Fin N→ℕ}{F:(Fin N→ℂ)→ℂ}(hF:good u F)(a:ℂ):
 good u (fun x=>a*F x):=by
 unfold good
 simp_rw [show ∀x,weight u x*(a*F x)=a*(weight u x*F x) by intro x;ring]
 exact hF.const_mul a
lemma expect_const{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)(c:ℂ):
 expect u (fun _=>c)=c:=by
 unfold expect
 rw [integral_mul_const,total_weight u hu]
 field_simp [show (N.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero N]
lemma expect_mul{N:ℕ}(u:Fin N→ℕ)(F:(Fin N→ℂ)→ℂ)(a:ℂ):
 expect u (fun x=>a*F x)=a*expect u F:=by
 unfold expect
 simp_rw [show ∀x,weight u x*(a*F x)=a*(weight u x*F x) by intro x;ring]
 rw [integral_const_mul]
 ring
lemma expect_add{N:ℕ}{u:Fin N→ℕ}{F G:(Fin N→ℂ)→ℂ}(hF:good u F)(hG:good u G):
 expect u (fun x=>F x+G x)=expect u F+expect u G:=by
 unfold expect
 simp_rw [mul_add]
 rw [integral_add hF hG,add_div]
def affine{N:ℕ}(a b:ℂ)(F:(Fin N→ℂ)→ℂ)(x:Fin N→ℂ):ℂ:=a+b*F x
theorem expect_affine{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u){F:(Fin N→ℂ)→ℂ}
 (hF:good u F)(a b:ℂ):expect u (affine a b F)=a+b*expect u F:=by
 unfold affine
 rw [expect_add (good_const u a) (good_mul hF b),expect_const hu,expect_mul]
def variance{N:ℕ}(u:Fin N→ℕ)(F:(Fin N→ℂ)→ℂ):ℂ:=
 expect u (fun x=>F x*F x)-(expect u F)^2
theorem affine_variance{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u){F:(Fin N→ℂ)→ℂ}
 (hF:good u F)(hFF:good u (fun x=>F x*F x))(a b:ℂ):
 variance u (affine a b F)=b^2*variance u F:=by
 unfold variance
 rw [expect_affine hu hF]
 have E:(fun x=>affine a b F x*affine a b F x)=
    (fun x=>a^2+(2*a*b*F x+b^2*(F x*F x))):=by funext x;unfold affine;ring
 rw [E,expect_add (good_const u (a^2)) (good_add (good_mul hF (2*a*b)) (good_mul hFF (b^2))),
   expect_const hu,expect_add (good_mul hF (2*a*b)) (good_mul hFF (b^2)),expect_mul,expect_mul]
 ring
theorem variance_stat{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℂ):variance u (stat f)=connected u f f:=by
 unfold variance connected
 ring
#print axioms expect_affine
#print axioms affine_variance
end AdS5CFT4.Moduli.LLM.Probe
