import AdS5CFT4.Localization.MassWilsonFourthWeak
import AdS5CFT4.Localization.MassWilsonWeakCovariance
/-! The actual SU(N) and U(N) circular Wilson mass-fourth source.
Common-center factor cancels in both separate cumulants. A
fixed signed Wilson source has an independently measured m²
and m⁴ weak-coefficient relation, including all finite colors. -/
noncomputable section
open MeasureTheory Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson
open MassAction MassLinear MassKernel MassPairs MassHessian
open AdS5CFT4.SUSY.SphereFourth
def circleFourth{N:ℕ}(N0:0<N)(b:Bool)(s t:ℝ):ℝ:=mixedFourth (circleTest N0 b t) s

theorem avg_center{N:ℕ}(N0:0<N)(G:cartan N→ℝ)
    (G0:∀x:cartan N,∀c:ℝ,G (fun i↦x i+c)=G x)(t:ℝ)
    (I:∀b:Bool,∀i:Fin N,Integrable (fun x:cartan N↦oneBody b t x i*G x) (weylMeasure N)):
    avg (circleTest N0 true t) G=avg (circleTest N0 false t) G:=by
  unfold avg
  change _=_
  simp only [circleTest]
  rw [trace_center_factor N0 G G0 t I,vacuum_center N0 t]
  exact mul_div_mul_left _ _ (exp_pos _).ne'

theorem full_fourth_shift{N:ℕ}(s:ℝ)(x:cartan N)(c:ℝ):
    3*(insert s (fun i↦x i+c))^2+L4 s (fun i↦x i+c) 0=
      3*(insert s x)^2+L4 s x 0:=by
  have E(i j:Fin N):gap s (fun i↦x i+c) i j=gap s x i j:=by unfold gap;ring
  rw [insertion_shift s x c]
  simp only [L4,E]

theorem circle_fourth_center{N:ℕ}(N0:0<N)(s t:ℝ):
    circleFourth N0 true s t=circleFourth N0 false s t:=by
  unfold circleFourth
  simp only [measured_difference]
  rw [avg_center N0 _ (full_fourth_shift s) t (fun b i↦weighted_full_int (markTest N0 b t i) s),
    avg_center N0 _ (insertion_shift s) t (fun b i↦mark_insert_int N0 b s t i)]

theorem unit_pair{N:ℕ}(N0:0<N):avg (unitTest N) (pair 2)=2*N*((N:ℝ)^2-1):=by
  unfold avg unitTest
  simp only [one_mul]
  rw [measure_one]
  exact measured_pair_two N0

theorem circle_fourth_weak{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ):
    Tendsto (fun s:ℝ↦circleFourth N0 b s t/s^2) (𝓝[≠] 0)
      (𝓝 (-120*moment 5*(avg (circleTest N0 b t) (pair 2)-2*N*((N:ℝ)^2-1)))):=by
  unfold circleFourth
  simpa only [unit_pair N0] using weak_mixed_fourth (circleTest N0 b t)

theorem cross_weak_relation{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ):
    Tendsto (fun s:ℝ↦(moment 3*circleFourth N0 b s t+20*moment 5*circleMixed N0 b s t)/s^2)
      (𝓝[≠] 0) (𝓝 0):=by
  let d:=avg (circleTest N0 b t) (pair 2)-2*N*((N:ℝ)^2-1)
  have A:=circle_fourth_weak N0 b t
  have B:=weak_circle_covariance N0 b t
  change Tendsto _ _ (𝓝 (6*moment 3*d)) at B
  have T:=(A.const_mul (moment 3)).add (B.const_mul (20*moment 5))
  change Tendsto _ _ (𝓝 (moment 3*(-120*moment 5*d)+20*moment 5*(6*moment 3*d))) at T
  rw [show moment 3*(-120*moment 5*d)+20*moment 5*(6*moment 3*d)=0 by ring] at T
  convert T using 1
  funext s
  ring
#print axioms circle_fourth_center
#print axioms circle_fourth_weak
#print axioms cross_weak_relation
end AdS5CFT4.Localization.MassWilson
