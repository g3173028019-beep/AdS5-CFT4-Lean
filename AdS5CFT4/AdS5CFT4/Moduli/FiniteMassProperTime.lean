import AdS5CFT4.Moduli.FiniteMassQuark
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
/-! A genuine proper-time reparametrization of the finite mass endpoint
and its exact nonlinear radiation-reaction equation. An inverse exists
locally by the inverse function theorem: it is not an assumed trajectory
or a formal replacement d/dτ by a symbol. -/
noncomputable section
namespace AdS5CFT4.Moduli.RetardedString.FiniteMass
open Matrix Filter MeasureTheory
open scoped Topology
def clock(X:Trajectory)(z s:ℝ):ℝ:=∫t in (0:ℝ)..s,red X z t
theorem clock_derivative(X:Trajectory)(z s:ℝ)(cont:Continuous (acc2 X)):
    HasStrictDerivAt (clock X z) (red X z s) s:=by
  have c:Continuous (red X z):=by unfold red;fun_prop
  exact c.integral_hasStrictDerivAt 0 s
theorem balance {T L z:ℝ}(hT:0<T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(tim:z^2*acc2 X s<1)(μ:Fin 4):
    force T L z X s μ-radiated T L z X s μ=(mass T L z*X.a s μ)/red X z s:=by
  rw [finite_radiation hT hL hz X s tim,force,radiation,(near_derivative T L X s z μ).deriv,mass];ring
theorem nonlinear_equation {T L z:ℝ}(hT:0<T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)
    (cont:Continuous (acc2 X))(tim:∀t,z^2*acc2 X t<1):
    ∃inv:ℝ→ℝ, inv (clock X z s)=s ∧ (∀ᶠ t in 𝓝 (clock X z s),clock X z (inv t)=t) ∧
      (∀μ,HasDerivAt (fun t↦pos X (inv t) z μ) (velocity X z s μ) (clock X z s)) ∧
      ∀μ,HasDerivAt (fun t↦dressed T L z X (inv t) μ)
        (force T L z X s μ-radiated T L z X s μ) (clock X z s):=by
  have d:=clock_derivative X z s cont
  have hn: red X z s ≠ 0:=(proper_red X z s (tim s)).1.ne'
  let g:=d.localInverse (clock X z) (red X z s) s hn
  have g0:g (clock X z s)=s:=(d.eventually_left_inverse hn).self_of_nhds
  have dg:HasDerivAt g (red X z s)⁻¹ (clock X z s):=(d.to_localInverse hn).hasDerivAt
  refine ⟨g,g0,d.eventually_right_inverse hn,?_,?_⟩
  · intro μ;have a:HasDerivAt (fun t↦pos X t z μ) (timeTan X s z μ) (g (clock X z s)):=by rw [g0];exact tangent_time X s z μ
    exact (a.comp (clock X z s) dg).congr_deriv (by unfold velocity;ring)
  · intro μ
    have p: (fun t↦dressed T L z X (g t) μ)=fun t↦mass T L z*X.u (g t) μ:=
      funext fun t↦endpoint_momentum hT hL hz X _ (tim _) μ
    rw [p,balance hT hL hz X s (tim s) μ]
    have a:HasDerivAt (fun t↦X.u t μ) (X.a s μ) (g (clock X z s)):=by rw [g0];exact X.du s μ
    exact ((a.comp (clock X z s) dg).const_mul (mass T L z)).congr_deriv (by ring)
#print axioms nonlinear_equation
end AdS5CFT4.Moduli.RetardedString.FiniteMass
