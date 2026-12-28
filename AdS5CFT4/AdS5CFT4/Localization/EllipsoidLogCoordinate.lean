import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-! # Genuine derivatives under b=e^s, not a formal jet substitution
For any all-order smooth real f(s), compute the actual first
four derivatives of f(log b) at b>0. On b=1 the formulas
reduce to f′, f″−f′, f‴−3f″+2f′, and
f⁗−6f‴+11f″−6f′. This transports the checked log-squashing
Ward combination to the conventional ellipsoid variable.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidLogCoordinate

def d(f:ℝ→ℝ)(k:ℕ)(b:ℝ):ℝ:=iteratedDeriv k f (log b)
def pull(f:ℝ→ℝ)(b:ℝ):ℝ:=f (log b)
def J1(f:ℝ→ℝ)(b:ℝ):ℝ:=d f 1 b/b
def J2(f:ℝ→ℝ)(b:ℝ):ℝ:=(d f 2 b-d f 1 b)/b^2
def J3(f:ℝ→ℝ)(b:ℝ):ℝ:=(d f 3 b-3*d f 2 b+2*d f 1 b)/b^3
def J4(f:ℝ→ℝ)(b:ℝ):ℝ:=(d f 4 b-6*d f 3 b+11*d f 2 b-6*d f 1 b)/b^4

theorem d_chain {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f)(k:ℕ){b:ℝ}(B:0<b):
    HasDerivAt (d f k) (d f (k+1) b/b) b:=by
  have H:HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f (log b)) (log b):=by
    rw [iteratedDeriv_succ]
    exact ((F (k+1)).differentiable_iteratedDeriv' k (log b)).hasDerivAt
  have T:=H.comp b (hasDerivAt_log B.ne')
  unfold d
  simpa [Function.comp_def,div_eq_mul_inv] using T

theorem dJ1 {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f){b:ℝ}(B:0<b):
    HasDerivAt (J1 f) (J2 f b) b:=by
  have H:=(d_chain F 1 B).div (hasDerivAt_id' b) B.ne'
  unfold J1 J2
  convert H using 1 <;> (try simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply]) <;>field_simp [B.ne'] <;>ring

theorem dJ2 {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f){b:ℝ}(B:0<b):
    HasDerivAt (J2 f) (J3 f b) b:=by
  have H:=((d_chain F 2 B).sub (d_chain F 1 B)).div ((hasDerivAt_id' b).pow 2)
    (pow_ne_zero _ B.ne')
  unfold J2 J3
  convert H using 1 <;> (try simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply]) <;>field_simp [B.ne'] <;>ring

theorem dJ3 {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f){b:ℝ}(B:0<b):
    HasDerivAt (J3 f) (J4 f b) b:=by
  have H:=(((d_chain F 3 B).sub ((d_chain F 2 B).const_mul 3)).add
    ((d_chain F 1 B).const_mul 2)).div ((hasDerivAt_id' b).pow 3) (pow_ne_zero _ B.ne')
  unfold J3 J4
  convert H using 1 <;> (try simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply]) <;>field_simp [B.ne'] <;>ring

theorem first {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f){b:ℝ}(B:0<b):
    iteratedDeriv 1 (pull f) b=J1 f b:=by
  rw [iteratedDeriv_one]
  exact (d_chain F 0 B).deriv

theorem second {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f){b:ℝ}(B:0<b):
    iteratedDeriv 2 (pull f) b=J2 f b:=by
  rw [iteratedDeriv_succ (n:=1)]
  have E:iteratedDeriv 1 (pull f)=ᶠ[𝓝 b] J1 f:=by
    filter_upwards [lt_mem_nhds B] with x X
    exact first F X
  rw [E.deriv_eq]
  exact (dJ1 F B).deriv

theorem third {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f){b:ℝ}(B:0<b):
    iteratedDeriv 3 (pull f) b=J3 f b:=by
  rw [iteratedDeriv_succ (n:=2)]
  have E:iteratedDeriv 2 (pull f)=ᶠ[𝓝 b] J2 f:=by
    filter_upwards [lt_mem_nhds B] with x X
    exact second F X
  rw [E.deriv_eq]
  exact (dJ2 F B).deriv

theorem fourth {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f){b:ℝ}(B:0<b):
    iteratedDeriv 4 (pull f) b=J4 f b:=by
  rw [iteratedDeriv_succ (n:=3)]
  have E:iteratedDeriv 3 (pull f)=ᶠ[𝓝 b] J3 f:=by
    filter_upwards [lt_mem_nhds B] with x X
    exact third F X
  rw [E.deriv_eq]
  exact (dJ3 F B).deriv

theorem odd_jet {f:ℝ→ℝ}(E:Function.Even f)(k:ℕ)(K:Odd k):
    iteratedDeriv k f 0=0:=by
  have H:(fun s ↦f (-s))=f:=funext E
  have T:=iteratedDeriv_comp_neg k f (0:ℝ)
  rw [H,neg_zero,K.neg_one_pow] at T
  simp only [smul_eq_mul,neg_one_mul] at T
  linarith only [T]

theorem even_second {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f)(E:Function.Even f):
    iteratedDeriv 2 (pull f) 1=iteratedDeriv 2 f 0:=by
  rw [second F (by norm_num)]
  simp [J2,d,odd_jet E 1 (by decide :Odd 1)]

theorem even_fourth {f:ℝ→ℝ}(F:∀n:ℕ,ContDiff ℝ n f)(E:Function.Even f):
    iteratedDeriv 4 (pull f) 1=iteratedDeriv 4 f 0+11*iteratedDeriv 2 f 0:=by
  rw [fourth F (by norm_num)]
  simp [J4,d,odd_jet E 1 (by decide :Odd 1),odd_jet E 3 (by decide :Odd 3)]

#print axioms even_second
#print axioms even_fourth
end AdS5CFT4.Localization.EllipsoidLogCoordinate
