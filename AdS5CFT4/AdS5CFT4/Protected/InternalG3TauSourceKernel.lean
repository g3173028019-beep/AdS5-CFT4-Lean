import AdS5CFT4.Protected.CommonKernelMass
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! Actual separated source normal derivative for the internal
G3 light/heavy scalar pair and marginal τ. The derivative is taken
at fixed original boundary point before changing to the scaled
long-leg coordinates. Dimensions are q and p=q+4 (extremal). -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten
open scoped Topology
abbrev E4:=E 4
def sourceNorm(d:ℕ):ℝ:=(kernelMass 4 d)⁻¹
def bulk(d:ℕ)(z:ℝ)(X a:E4):ℝ:=sourceNorm d*(z/(dist X a^2+z^2))^d
def frac(z:ℝ)(X a:E4):ℝ:=z^2/(dist X a^2+z^2)
def short(d:ℕ)(z:ℝ)(X a:E4):ℝ:=((dist X a^2+z^2)^d)⁻¹

theorem actual_bulk_normal(d:ℕ)(hd:0<d)(z:ℝ)(hz:0<z)(X a:E4):
 z*deriv (fun h=>bulk d h X a) z=bulk d z X a*((d:ℝ)-2*d*frac z X a):=by
 let B:=dist X a^2+z^2
 have posB:0<B:=by unfold B;positivity
 have Hd:HasDerivAt (fun h:ℝ=>dist X a^2+h^2) (2*z) z:=by
   convert ((hasDerivAt_id z).pow 2).const_add (dist X a^2) using 1 <;>simp [Pi.pow_apply] <;>ring
 have D:=((hasDerivAt_id z).div Hd posB.ne').pow d
 have T:HasDerivAt (fun h=>bulk d h X a)
    (sourceNorm d*((d:ℝ)*(z/B)^(d-1)*((1*B-z*(2*z))/B^2))) z:=by
   exact D.const_mul (sourceNorm d)
 rw [T.deriv]
 have E:(z/B)^d=(z/B)^(d-1)*(z/B):=by
   conv_lhs=>rw [show d=d-1+1 by omega,pow_succ]
 unfold bulk frac
 change z*(sourceNorm d*((d:ℝ)*(z/B)^(d-1)*((1*B-z*(2*z))/B^2)))=
   sourceNorm d*(z/B)^d*((d:ℝ)-2*d*(z^2/B))
 rw [E]
 field_simp [posB.ne'] <;>ring

lemma bulk_factor(d:ℕ)(z:ℝ)(X a:E4):bulk d z X a=sourceNorm d*z^d*short d z X a:=by
 unfold bulk short;rw [div_pow,div_eq_mul_inv];ring
lemma short_pos(d:ℕ){z:ℝ}(hz:0<z)(X a:E4):0<short d z X a:=by unfold short;positivity
lemma frac_bounds{z:ℝ}(hz:0<z)(X a:E4):0≤frac z X a∧frac z X a≤1:=by
 unfold frac
 exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (dist X a)])⟩

/-- Original radial current before scaling boundary coordinates.
Here t is the marginal leg at y, f the long scalar at w,
and g the short scalar at x. Unit AdS radius; the physical L³
metric-density factor multiplies this expression. -/
def sourceFlux(q:ℕ)(z:ℝ)(X x y w:E4):ℝ:=
 z⁻¹^3*(bulk 4 z X y*(deriv (fun h=>bulk (q+4) h X w*bulk q h X x) z)-
    bulk (q+4) z X w*bulk q z X x*deriv (fun h=>bulk 4 h X y) z)

lemma shifted_source_factor(q:ℕ)(hq:0<q)(z:ℝ)(hz:0<z)(X x y w:E4):
 z^4*sourceFlux q z X x y w=
 bulk (q+4) z X w*bulk q z X x*bulk 4 z X y*
   (((q+4:ℕ):ℝ)*(1-2*frac z X w)+(q:ℝ)*(1-2*frac z X x)-4*(1-2*frac z X y)):=by
 have h(p:ℕ)(a:E4):DifferentiableAt ℝ (fun h=>bulk p h X a) z:=by
   unfold bulk
   fun_prop (disch:=positivity)
 unfold sourceFlux
 rw [deriv_fun_mul (h (q+4) w) (h q x)]
 have E(p:ℕ)(hp:0<p)(a:E4):deriv (fun h=>bulk p h X a) z=
    bulk p z X a*((p:ℝ)-2*p*frac z X a)/z:=
   (eq_div_iff hz.ne').2 (by rw [mul_comm,actual_bulk_normal p hp z hz X a])
 rw [E (q+4) (by omega),E q hq,E 4 (by decide)]
 field_simp [hz.ne']
 ring

#print axioms actual_bulk_normal
#print axioms shifted_source_factor
end AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
