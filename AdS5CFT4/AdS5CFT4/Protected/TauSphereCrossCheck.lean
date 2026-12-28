import AdS5CFT4.Localization.JanusSphere
import AdS5CFT4.Protected.TauMarginalDictionary
/-! Independent cross-check against the original measured S4
Gaussian in the other lane. Differentiate the actual log norm
of the finite-rank sphere integral, not a postulated Kähler
potential. The ratio to the separated free marginal convention
is then exact. The full sphere Ward identity and its contact
scheme dependence are still independent physical inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open AdS5CFT4.Localization JanusGaugeFrame JanusSphere
open Real Filter
open scoped Topology
def sphereLog(N:ℕ)(y:ℝ):ℝ:=log ‖Z N (y:ℂ)‖
lemma original_log_sphere(N:ℕ)(hN:0<N){y:ℝ}(hy:0<y):
 sphereLog N y=(((N:ℝ)^2-1)/2)*(log π-log y):=by
 unfold sphereLog
 rw [logZ hN (show 0<(y:ℂ).re from hy),Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
 have H:1≤N^2:=by have K:0<N^2:=pow_pos hN 2; omega
 rw [Nat.cast_sub H];push_cast;rfl
theorem sphere_log_derivative(N:ℕ)(hN:0<N){y:ℝ}(hy:0<y):
 HasDerivAt (sphereLog N) (-((N:ℝ)^2-1)/(2*y)) y:=by
 have E:(sphereLog N)=ᶠ[𝓝 y] (fun t=>(((N:ℝ)^2-1)/2)*(log π-log t)):=by
   filter_upwards [lt_mem_nhds hy] with t ht
   exact original_log_sphere N hN ht
 have H:=(((hasDerivAt_log hy.ne').const_sub (log π)).const_mul (((N:ℝ)^2-1)/2))
 have F:HasDerivAt (fun t=>(((N:ℝ)^2-1)/2)*(log π-log t)) (-((N:ℝ)^2-1)/(2*y)) y:=by convert H using 1 <;>ring
 exact F.congr_of_eventuallyEq E
theorem sphere_log_second(N:ℕ)(hN:0<N){y:ℝ}(hy:0<y):
 HasDerivAt (fun t=>deriv (sphereLog N) t) (((N:ℝ)^2-1)/(2*y^2)) y:=by
 have E:(fun t=>deriv (sphereLog N) t)=ᶠ[𝓝 y] (fun t=>-((N:ℝ)^2-1)/(2*t)):=by
   filter_upwards [lt_mem_nhds hy] with t ht
   exact (sphere_log_derivative N hN ht).deriv
 have H:HasDerivAt (fun t:ℝ=>-((N:ℝ)^2-1)/(2*t)) (((N:ℝ)^2-1)/(2*y^2)) y:=by
   convert (hasDerivAt_const y (-((N:ℝ)^2-1))).fun_div ((hasDerivAt_id' y).const_mul 2) (by positivity) using 1
   field_simp [hy.ne'] <;>ring
 exact H.congr_of_eventuallyEq E
/-- The sphere Gaussian is independent of Re τ, so the Wirtinger
mixed derivative is one fourth of the y second derivative. -/
def sphereMixed(N:ℕ)(y:ℝ):ℝ:=deriv (fun t=>deriv (sphereLog N) t) y/4
theorem sphere_hessian_cross(N:ℕ)(hN:0<N){y:ℝ}(hy:0<y):
 sphereMixed N y=((N:ℝ)^2-1)/(8*y^2) ∧
 (12/π^4)*sphereMixed N y=freeCoefficient N y/2:=by
 unfold sphereMixed
 rw [(sphere_log_second N hN hy).deriv]
 unfold freeCoefficient
 constructor <;>field_simp [hy.ne',Real.pi_ne_zero] <;>ring
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.sphere_log_second
#print axioms AdS5CFT4.Protected.Tau.sphere_hessian_cross
