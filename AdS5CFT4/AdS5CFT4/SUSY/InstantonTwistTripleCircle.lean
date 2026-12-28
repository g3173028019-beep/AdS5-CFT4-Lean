import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
/-! Genuine complex contour of one triple-pole instanton
propagator (source arXiv:1609.08164 Eq.4.18–4.19).
The small circle does not meet the propagator pole.
The original affine denominator derivative and Cauchy
formula establish the actual coefficients, including all
negative Laurent orders and the analytic zero modes. -/
noncomputable section
namespace AdS5CFT4.SUSY.InstantonTwist
open Filter Set Complex Metric
open scoped Topology

def tripleBase(A B z:ℂ):ℂ:=1/(A-B*z)^3
def tripleJet(A B:ℂ)(n:ℕ)(z:ℂ):ℂ:=
 (((n+2).factorial:ℂ)/2*B^n)/(A-B*z)^(n+3)
lemma triple_jet_zero(A B:ℂ):tripleJet A B 0=tripleBase A B:=by
 funext z;norm_num [tripleJet,tripleBase]
lemma triple_den_deriv(A B z:ℂ):HasDerivAt (fun w=>A-B*w) (-B) z:=by
 have H:=HasDerivAt.const_sub A ((hasDerivAt_id z).const_mul B)
 simpa only [mul_one,id_eq] using H
lemma triple_jet_deriv(A B:ℂ)(n:ℕ)(z:ℂ)(h:A-B*z≠0):
 HasDerivAt (tripleJet A B n) (tripleJet A B (n+1) z) z:=by
 let c:ℂ:=((n+2).factorial:ℂ)/2*B^n
 let m:ℤ:= -((n+3:ℕ):ℤ)
 have H:=((hasDerivAt_zpow m (A-B*z) (Or.inl h)).comp z (triple_den_deriv A B z)).const_mul c
 have F:(fun w:ℂ=>c*(A-B*w)^m)=tripleJet A B n:=by
   funext w
   change c*(A-B*w)^(-((n+3:ℕ):ℤ))=c/(A-B*w)^(n+3)
   rw [zpow_neg,zpow_natCast,div_eq_mul_inv]
 have H':HasDerivAt (fun w:ℂ=>c*(A-B*w)^m)
     (c*((m:ℂ)*(A-B*z)^(m-1)*(-B))) z:=by
   simpa only [Function.comp_apply] using H
 rw [F] at H'
 have Cfact:((n+1+2).factorial:ℂ)=((n+3:ℕ):ℂ)*((n+2).factorial:ℂ):=by
   exact_mod_cast (show (n+1+2).factorial=(n+3)*(n+2).factorial by
     rw [show n+1+2=n+2+1 by omega,Nat.factorial_succ])
 have Hnext:tripleJet A B (n+1) z=((n+3:ℕ):ℂ)*B*c*((A-B*z)^(n+1+3))⁻¹:=by
   unfold tripleJet c
   rw [Cfact,pow_succ B,div_eq_mul_inv]
   ring
 have C:c*((m:ℂ)*(A-B*z)^(m-1)*(-B))=tripleJet A B (n+1) z:=by
   have E:m-1= -((n+1+3:ℕ):ℤ):=by unfold m;omega
   rw [E,zpow_neg,zpow_natCast,Hnext]
   unfold m
   simp only [Int.cast_neg,Int.cast_natCast]
   ring
 rwa [C] at H'

theorem triple_iterated(A B:ℂ)(n:ℕ)(z:ℂ)(h:A-B*z≠0):
 iteratedDeriv n (tripleBase A B) z=tripleJet A B n z:=by
 induction n generalizing z with
 | zero=>simp [iteratedDeriv_zero,triple_jet_zero]
 | succ n ih=>
   rw [iteratedDeriv_succ]
   have E:∀ᶠ w in 𝓝 z,A-B*w≠0:=
      (isOpen_ne.preimage (by fun_prop : Continuous (fun w:ℂ=>A-B*w))).eventually_mem h
   have F:iteratedDeriv n (tripleBase A B)=ᶠ[𝓝 z] tripleJet A B n:=
      E.mono (fun w hw=>ih w hw)
   rw [F.deriv_eq,(triple_jet_deriv A B n z h).deriv]

lemma triple_differentiable(A B:ℂ)(R:ℝ)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 DifferentiableOn ℂ (tripleBase A B) (closedBall 0 R):=by
 intro z hz
 rw [←triple_jet_zero]
 exact (triple_jet_deriv A B 0 z (h z hz)).differentiableAt.differentiableWithinAt
lemma triple_choose_factor(n:ℕ):
 ((n+2).factorial:ℂ)=((n+2).choose 2:ℂ)*2*(n.factorial:ℂ):=by
 have H:=Nat.choose_mul_factorial_mul_factorial (show 2≤n+2 by omega)
 rw [show n+2-2=n by omega] at H
 norm_num at H
 exact_mod_cast H.symm

def circleUnit:ℂ:=2*(Real.pi:ℂ)*I
lemma circleUnit_ne:circleUnit≠0:=by
 unfold circleUnit
 exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
def tripleNegCircle(A B:ℂ)(R:ℝ)(n:ℕ):ℂ:=
 circleUnit⁻¹*(∮ z in C(0,R), (1/z^(n+1))*tripleBase A B z)
theorem actual_triple_circle(A B:ℂ)(R:ℝ)(n:ℕ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 tripleNegCircle A B R n=((n+2).choose 2:ℂ)*B^n/A^(n+3):=by
 have hA:A≠0:=by simpa using h 0 (mem_closedBall_self hR.le)
 have D:=(triple_differentiable A B R h).circleIntegral_one_div_sub_center_pow_smul hR n
 simp only [sub_zero,smul_eq_mul] at D
 rw [tripleNegCircle,D,triple_iterated A B n 0 (by simpa using hA)]
 unfold tripleJet
 rw [triple_choose_factor]
 simp only [mul_zero,sub_zero]
 have F:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 unfold circleUnit
 field_simp [hA,F,Complex.I_ne_zero,show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
 <;>ring

theorem actual_triple_positive_circle(A B:ℂ)(R:ℝ)(n:ℕ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 (∮ z in C(0,R),z^n*tripleBase A B z)=0:=by
 have F:DifferentiableOn ℂ (fun z:ℂ=>z^n*tripleBase A B z) (closedBall 0 R):=
    (differentiableOn_id.pow n).mul (triple_differentiable A B R h)
 exact ((F.mono closure_ball_subset_closedBall).diffContOnCl).circleIntegral_eq_zero hR.le

#print axioms triple_iterated
#print axioms actual_triple_circle
#print axioms actual_triple_positive_circle
end AdS5CFT4.SUSY.InstantonTwist
