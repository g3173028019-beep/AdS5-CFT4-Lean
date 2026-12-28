import AdS5CFT4.Localization.EllipsoidGaussianDictionary
import AdS5CFT4.Localization.DefectResponse
/-! # Independent finite-N tuned-ellipsoid Wilson squashing derivative
After the actual one-loop cutoff convergence, the two localized
ellipsoid circle insertions act by b or b⁻¹ on the source.
Differentiate the exact measured Gaussian SU(N) result, with
its finite-N center factor, and compare to our already verified
circle coupling response. Physical equality of this response
to emitted radiation and the mass-fixed squashing derivative
requires the named defect Ward identity and mass-reflection
analyticity; no entire ellipsoid SUSY background is derived.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidWilsonSquashing

def t(N:ℕ)(lam:ℝ):ℝ:=sqrt (lam/(4*N))
def plus(N:ℕ)(lam b:ℝ):ℝ:=wilsonSU N (b*t N lam)
def minus(N:ℕ)(lam b:ℝ):ℝ:=wilsonSU N (t N lam/b)

theorem source_eq {N:ℕ}(N0:0<N){lam:ℝ}(L:0≤lam):
    t N lam=sqrt lam/(2*sqrt N):=by
  unfold t
  rw [sqrt_div L,sqrt_mul (by norm_num :0≤(4:ℝ))]
  norm_num

theorem plus_actual {N:ℕ}(N0:0<N){b lam:ℝ}(B:0<b)(L:0≤lam):
    Tendsto (EllipsoidGaussianDictionary.firstCircle N b lam) atTop (𝓝 (plus N lam b)):=by
  rw [plus,source_eq N0 L]
  convert (EllipsoidGaussianDictionary.circle_limits N0 B lam).1 using 2 <;>ring

theorem minus_actual {N:ℕ}(N0:0<N){b lam:ℝ}(B:0<b)(L:0≤lam):
    Tendsto (EllipsoidGaussianDictionary.secondCircle N b lam) atTop (𝓝 (minus N lam b)):=by
  rw [minus,source_eq N0 L]
  convert (EllipsoidGaussianDictionary.circle_limits N0 B lam).2 using 2 <;>ring

theorem plus_scaled {N:ℕ}{b lam:ℝ}(B:0<b)(L:0≤lam):
    plus N lam b=circleSU N (b^2*lam):=by
  unfold plus t circleSU
  rw [show b^2*lam/(4*N)=b^2*(lam/(4*N)) by ring,sqrt_mul (sq_nonneg b),sqrt_sq B.le]

theorem circle_log_deriv {N:ℕ}(N0:0<N){lam:ℝ}(L:0<lam):
    HasDerivAt (fun l ↦log (circleSU N l)) (deriv (fun l ↦log (circleSU N l)) lam) lam:=by
  have P:0<lam/(4*(N:ℝ)):=div_pos L (by positivity)
  have H:=(sourceSULogSlope N0 P).comp lam ((hasDerivAt_id' lam).div_const (4*(N:ℝ)))
  have E:(fun l ↦log (circleSU N l))=ᶠ[𝓝 lam]
      ((fun z ↦log (exp (-z/(2*N))*sourceLoop N z)) ∘ fun l ↦l/(4*N)):=by
    filter_upwards [lt_mem_nhds L] with l Q
    rw [circleSU_eq N0 l Q.le]
    rfl
  have D:=H.congr_of_eventuallyEq E
  rw [D.deriv]
  exact D

theorem plus_derivative {N:ℕ}(N0:0<N){lam:ℝ}(L:0<lam):
    HasDerivAt (fun b ↦log (plus N lam b)) (4*π^2*circleResponse (circleSU N) lam) 1:=by
  have H:HasDerivAt (fun b:ℝ ↦b^2*lam) (2*lam) 1:=by
    convert (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const lam) using 1 <;>norm_num
  have P:HasDerivAt (fun l:ℝ ↦log (circleSU N l)) (deriv (fun l ↦log (circleSU N l)) lam) ((fun b:ℝ ↦b^2*lam) 1):=by
    simpa using circle_log_deriv N0 L
  have D:=P.comp (1:ℝ) H
  have E:(fun b ↦log (plus N lam b))=ᶠ[𝓝 (1:ℝ)] ((fun l ↦log (circleSU N l)) ∘ fun b ↦b^2*lam):=by
    filter_upwards [lt_mem_nhds (by norm_num :0<(1:ℝ))] with b B
    rw [plus_scaled B L.le]
    rfl
  -- the inner derivative is at 1² λ=λ
  convert D.congr_of_eventuallyEq E using 1
  unfold circleResponse
  field_simp [pi_ne_zero] <;>ring

theorem minus_derivative {N:ℕ}(N0:0<N){lam:ℝ}(L:0<lam):
    HasDerivAt (fun b ↦log (minus N lam b)) (-(4*π^2*circleResponse (circleSU N) lam)) 1:=by
  have H:HasDerivAt (fun b:ℝ ↦b⁻¹) (-1) 1:=by simpa using hasDerivAt_inv (by norm_num : (1:ℝ)≠0)
  have P:HasDerivAt (fun b:ℝ ↦log (plus N lam b)) (4*π^2*circleResponse (circleSU N) lam) ((fun b:ℝ ↦b⁻¹) 1):=by
    simpa using plus_derivative N0 L
  have D:HasDerivAt (fun b ↦log (plus N lam b⁻¹)) ((4*π^2*circleResponse (circleSU N) lam)*(-1)) 1:=by
    simpa only [Function.comp_def] using P.comp (1:ℝ) H
  have E:(fun b ↦log (plus N lam b⁻¹))=fun b ↦log (minus N lam b):=by
    funext b
    unfold plus minus
    rw [div_eq_mul_inv,mul_comm]
  rw [E,mul_neg_one] at D
  exact D

theorem squashing_response {N:ℕ}(N0:0<N){lam:ℝ}(L:0<lam):
    deriv (fun b ↦log (plus N lam b)) 1/(4*π^2)=circleResponse (circleSU N) lam:=by
  rw [(plus_derivative N0 L).deriv]
  field_simp [pi_ne_zero]

#print axioms plus_derivative
#print axioms minus_derivative
#print axioms squashing_response
end AdS5CFT4.Localization.EllipsoidWilsonSquashing
