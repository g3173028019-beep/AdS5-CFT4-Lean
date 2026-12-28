import AdS5CFT4.Gauge.JanusTTField
import AdS5CFT4.Protected.JanusDilatonProper
/-! Separated static AdS4 shear and proper-radial Sturm operator.
The two UV source conditions are independent; the constant and
nonconstant zero-frequency radial solutions cannot satisfy both. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open Real Filter Set
open scoped Topology
def separated(h Z:ℝ→ℝ):Field:=fun t r=>h t*Z r
theorem separated_parts(h Z:ℝ→ℝ)(hh:Differentiable ℝ h)(hZ:Differentiable ℝ Z)(t r:ℝ):
    part 0 (separated h Z) t r=deriv h t*Z r ∧
    part 1 (separated h Z) t r=h t*deriv Z r:=by
  constructor
  · change deriv (fun x=>h x*Z r) t=_
    exact ((hh t).hasDerivAt.mul_const _).deriv
  · change deriv (fun x=>h t*Z x) r=_
    exact ((hZ r).hasDerivAt.const_mul _).deriv
theorem separated_second(h Z:ℝ→ℝ)(hh:Differentiable ℝ h)(hZ:Differentiable ℝ Z)
    (h₂:DifferentiableAt ℝ (deriv h) t)(Z₂:DifferentiableAt ℝ (deriv Z) r):
    HasDerivAt (fun x=>part 0 (separated h Z) x r) (deriv (deriv h) t*Z r) t ∧
    HasDerivAt (fun x=>part 1 (separated h Z) t x) (h t*deriv (deriv Z) r) r:=by
  constructor
  · convert h₂.hasDerivAt.mul_const (Z r) using 1
    funext x;exact (separated_parts h Z hh hZ x r).1
  · convert Z₂.hasDerivAt.const_mul (h t) using 1
    funext x;exact (separated_parts h Z hh hZ t x).2
def radialFlux(A h:ℝ→ℝ)(t:ℝ):ℝ:=exp (4*A t)*deriv h t
def properWeight(A:ℝ→ℝ)(t:ℝ):ℝ:=exp (2*A t)
theorem radialFlux_jet(A h:ℝ→ℝ)(t:ℝ)(hA:DifferentiableAt ℝ A t)(h₂:DifferentiableAt ℝ (deriv h) t):
    HasDerivAt (radialFlux A h) (exp (4*A t)*(deriv (deriv h) t+4*deriv A t*deriv h t)) t:=by
  convert (((hA.hasDerivAt.const_mul 4).exp).mul h₂.hasDerivAt) using 1
  · rfl
  · ring
theorem original_radial_equation(A h Z:ℝ→ℝ)(e t r m2:ℝ)(rp:0<r)(he:e≠0)
    (hA:Differentiable ℝ A)(hAA:DifferentiableAt ℝ (deriv A) t)
    (hh:Differentiable ℝ h)(hZ:Differentiable ℝ Z)
    (h₂:DifferentiableAt ℝ (deriv h) t)(Z₂:DifferentiableAt ℝ (deriv Z) r)
    (slice:r^2*deriv (deriv Z) r-2*r*deriv Z r=m2*Z r)(hn:Z r≠0):
    (let F:=sheared A (separated h Z) e;
      fiberRicci A F t r 1/fib F t r 1=fiberRicci A F t r 2/fib F t r 2) ↔
      deriv (radialFlux A h) t+m2*properWeight A t*h t=0:=by
  have G:regField (separated h Z):=fun u z _=>⟨(hh u).mul_const _,(hZ z).const_mul _⟩
  obtain ⟨J,K⟩:=separated_second h Z hh hZ h₂ Z₂
  have S:=actual_shear_difference A (separated h Z) e t r rp hA G hAA
    ⟨J.differentiableAt,K.differentiableAt⟩
  dsimp only at S ⊢
  rw [←sub_eq_zero,S,(separated_parts h Z hh hZ t r).1,(separated_parts h Z hh hZ t r).2]
  have E0:part 0 (fun t r=>part 0 (separated h Z) t r) t r=deriv (deriv h) t*Z r:=J.deriv
  have E1:part 1 (fun t r=>part 1 (separated h Z) t r) t r=h t*deriv (deriv Z) r:=K.deriv
  rw [E0,E1,(radialFlux_jet A h t (hA t) h₂).deriv]
  have E:r^2*(h t*deriv (deriv Z) r)-2*r*(h t*deriv Z r)=m2*h t*Z r:=by
    linear_combination h t*slice
  rw [E]
  unfold properWeight
  have X:exp (4*A t)=exp (2*A t)*exp (2*A t):=by rw [←exp_add];congr 1;ring
  rw [X]
  constructor
  · intro H
    have C:deriv (deriv h) t*Z r+4*deriv A t*(deriv h t*Z r)+m2*h t*Z r/exp (2*A t)=0:=by
      exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (by norm_num) he)
    field_simp [(exp_pos (2*A t)).ne'] at C
    have Q:deriv (deriv h) t*exp (2*A t)+4*deriv A t*deriv h t*exp (2*A t)+m2*h t=0:=by
      apply (mul_eq_zero.mp (show Z r*(deriv (deriv h) t*exp (2*A t)+4*deriv A t*deriv h t*exp (2*A t)+m2*h t)=0 by
        linear_combination C)).resolve_left hn
    linear_combination exp (2*A t)*Q
  · intro H
    have Q:deriv (deriv h) t*exp (2*A t)+4*deriv A t*deriv h t*exp (2*A t)+m2*h t=0:=by
      apply (mul_eq_zero.mp (show exp (2*A t)*(deriv (deriv h) t*exp (2*A t)+4*deriv A t*deriv h t*exp (2*A t)+m2*h t)=0 by
        linear_combination H)).resolve_left (exp_pos _).ne'
    field_simp [(exp_pos (2*A t)).ne']
    linear_combination -2*e*Z r*Q
theorem no_double_source_zero_mode (A h:ℝ→ℝ)(hA:Differentiable ℝ A)
    (hh:Differentiable ℝ h)(h₂:Differentiable ℝ (deriv h))
    (eqn:∀t,deriv (radialFlux A h) t=0)
    (left:Tendsto h atBot (𝓝 0))(right:Tendsto h atTop (𝓝 0)):
    h=0:=by
  have D:Differentiable ℝ (radialFlux A h):=fun t=>(radialFlux_jet A h t (hA t) (h₂ t)).differentiableAt
  obtain ⟨a,ha⟩:=isOpen_univ.exists_is_const_of_deriv_eq_zero
    isPreconnected_univ D.differentiableOn (fun (x:ℝ) _=>eqn x)
  have H(t:ℝ):deriv h t=a/exp (4*A t):=by
    apply (eq_div_iff (exp_pos _).ne').2
    simpa [radialFlux,mul_comm] using ha t (mem_univ t)
  funext t
  change h t=0
  by_cases e:0≤a
  · have M:Monotone h:=monotone_of_deriv_nonneg hh (fun x=>by rw [H];exact div_nonneg e (exp_pos _).le)
    have P:h t≤0:=ge_of_tendsto right (by
      filter_upwards [eventually_ge_atTop t] with u hu;exact M hu)
    have Q:0≤h t:=le_of_tendsto left (by
      filter_upwards [eventually_le_atBot t] with u hu;exact M hu)
    exact le_antisymm P Q
  · have M:Antitone h:=antitone_of_deriv_nonpos hh (fun x=>by rw [H];exact div_nonpos_of_nonpos_of_nonneg (le_of_not_ge e) (exp_pos _).le)
    have P:h t≤0:=ge_of_tendsto left (by
      filter_upwards [eventually_le_atBot t] with u hu;exact M hu)
    have Q:0≤h t:=le_of_tendsto right (by
      filter_upwards [eventually_ge_atTop t] with u hu;exact M hu)
    exact le_antisymm P Q
#print axioms original_radial_equation
#print axioms no_double_source_zero_mode
end AdS5CFT4.Gauge.JanusTT
