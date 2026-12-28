import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! # Differentiation of the finite-rank sourced fermion polynomial
A second source derivative is a two-insertion moment, not the square
of the one-insertion value. Keep the trace/contraction term even for
N small. These are polynomial identities, not a saddle expansion. -/
open Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LiftedSourceJet
def U (R L V t:ℝ):=R+2*L*t+V*t^2
def D (L V t:ℝ):=2*L+2*V*t
def P (e:ℕ) (R L V t:ℝ):=(U R L V t)^e
private theorem uD (R L V t:ℝ):HasDerivAt (U R L V) (D L V t) t := by
  apply ((((hasDerivAt_id' t).const_mul (2*L)).const_add R).add (((hasDerivAt_id' t).pow 2).const_mul V)).congr_deriv
  simp [D];ring
private theorem dD (L V t:ℝ):HasDerivAt (D L V) (2*V) t := by unfold D;convert (((hasDerivAt_id' t).const_mul (2*V)).const_add (2*L)) using 1 <;>simp
theorem dP (e:ℕ) (R L V t:ℝ) (H:U R L V t≠0) :
    HasDerivAt (P e R L V) (P e R L V t*((e:ℝ)*D L V t/U R L V t)) t := by
  apply ((uD R L V t).pow e).congr_deriv
  cases e with
  | zero => simp
  | succ e => simp [P,pow_succ];field_simp [H] <;>ring
theorem two (e:ℕ) (R L V:ℝ) (R0:R≠0) :
    deriv (deriv (P e R L V)) 0=R^e*((e:ℝ)*2*V/R+(e:ℝ)*(e-1)*(2*L)^2/R^2) := by
  have H:U R L V 0≠0:=by simpa [U] using R0
  have E:deriv (P e R L V)=ᶠ[𝓝 0] fun t ↦P e R L V t*((e:ℝ)*D L V t/U R L V t) := by
    filter_upwards [(uD R L V 0).continuousAt.eventually_ne H] with t ht;exact (dP e R L V t ht).deriv
  have B:=(dP e R L V 0 H).mul (((dD L V 0).const_mul (e:ℝ)).div (uD R L V 0) H)
  rw [E.deriv_eq];erw [B.deriv];simp [U,D,P,Pi.div_apply];field_simp [R0] <;>ring
theorem one (e:ℕ) (R L V:ℝ) (R0:R≠0) :
    deriv (P e R L V) 0=R^e*((e:ℝ)*2*L/R) := by
  have E:=(dP e R L V 0 (by simpa [U] using R0)).deriv
  simpa [U,D,P,mul_assoc] using E
#print axioms two
end AdS5CFT4.Localization.LiftedSourceJet

