import AdS5CFT4.Localization.BoundaryMatterLargeFlavor
/-! Independent selected large-flavour half-space Gaussian scalar
boundary propagator. Boundary self-energy Σ(p)=u p and the field
multiplet Wick coefficients are explicitly the physical perturbative
inputs of Herzog et al. / Waddell 6.23 and Table 2. The original
boundary Green derivative and its reflection coefficient, plus
comparison to the actual localized moment limit, are derived. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter

def green(p y Y Ω:ℝ):ℝ:=(exp (-p*|y-Y|)+Ω*exp (-p*(y+Y)))/(2*p)
def omega(u:ℝ):ℝ:=(1-u)/(1+u)

theorem green_boundary{p Y:ℝ}(P:0<p)(Y0:0<Y)(Ω:ℝ):
    green p 0 Y Ω=(1+Ω)*exp (-p*Y)/(2*p)∧
    HasDerivAt (fun y↦green p y Y Ω) ((1-Ω)*exp (-p*Y)/2) 0:=by
  constructor
  · unfold green;rw [zero_sub,abs_neg,abs_of_pos Y0,zero_add];ring
  · let f:=fun y:ℝ↦(exp (p*(y-Y))+Ω*exp (-p*(y+Y)))/(2*p)
    have E:HasDerivAt f ((1-Ω)*exp (-p*Y)/2) 0:=by
      unfold f
      apply (((((hasDerivAt_id' (0:ℝ)).sub_const Y).const_mul p).exp).add
        ((((hasDerivAt_id' (0:ℝ)).add_const Y).const_mul (-p)).exp.const_mul Ω)).div_const (2*p) |>.congr_deriv
      simp only [zero_sub,zero_add,mul_one]
      rw [show p*(-Y)= -p*Y by ring]
      field_simp [P.ne'];ring
    apply E.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds Y0] with y yY
    unfold f green
    rw [abs_of_neg (sub_neg.mpr yY)]
    congr 2;ring

theorem reflection_exact{p Y u Ω:ℝ}(P:0<p)(Y0:0<Y)(U:0≤u):
    deriv (fun y↦green p y Y Ω) 0=u*p*green p 0 Y Ω ↔ Ω=omega u:=by
  obtain ⟨A,B⟩:=green_boundary P Y0 Ω
  rw [A,B.deriv]
  have E:0<exp (-p*Y):=exp_pos _
  have L:0<1+u:=by linarith
  unfold omega
  constructor
  · intro H
    apply (eq_div_iff L.ne').mpr
    have Q:u*p*((1+Ω)*exp (-p*Y)/(2*p))=u*(1+Ω)*exp (-p*Y)/2:=by field_simp [P.ne'] <;> ring
    rw [Q] at H
    have J:(1-Ω)=u*(1+Ω):=by
      apply mul_right_cancel₀ E.ne'
      linarith only [H]
    nlinarith
  · intro H
    rw [H]
    field_simp [P.ne',L.ne'];ring

-- The selected species reflection Wick values in the perturbative
-- input of 1807.01700, as normalized in Waddell Table 2.
def wickD(Ω:ℝ):ℝ:=15/(2*π^4)*(1+Ω^2)
def wickDDD(Ω:ℝ):ℝ:=35/(6*π^6)*(1+3*Ω^2)
def measuredD(n:ℕ)(s:ℝ):ℝ:=60/π^4*(1/4-iteratedDeriv 2 (F (hyperWeight n)) s)
def measuredDDD(n:ℕ)(s:ℝ):ℝ:=70/(3*π^6)-140/π^6*iteratedDeriv 2 (F (hyperWeight n)) s
theorem large_flavor_D{a:ℝ}(A:0<a):
    Tendsto (fun n:ℕ↦measuredD n (movingS a n)) atTop (𝓝 (wickD (omega (a^2/2)))):=by
  have H:=((actual_large_hessian A).const_sub (1/4)).const_mul (60/π^4)
  have E:wickD (omega (a^2/2))=(60/π^4)*(1/4-(a^2/2)/(2*(1+a^2/2)^2)):=by
    unfold wickD omega
    field_simp [pi_ne_zero,show (1+a^2/2)≠0 by positivity] <;> ring
  rw [E]
  exact H
theorem large_flavor_DDD{a:ℝ}(A:0<a):
    Tendsto (fun n:ℕ↦measuredDDD n (movingS a n)) atTop (𝓝 (wickDDD (omega (a^2/2)))):=by
  have H:=((actual_large_hessian A).const_mul (140/π^6)).const_sub (70/(3*π^6))
  have E:wickDDD (omega (a^2/2))=70/(3*π^6)-(140/π^6)*((a^2/2)/(2*(1+a^2/2)^2)):=by
    unfold wickDDD omega
    field_simp [pi_ne_zero,show (1+a^2/2)≠0 by positivity] <;> ring
  rw [E]
  exact H

#print axioms reflection_exact
#print axioms large_flavor_D
#print axioms large_flavor_DDD
end AdS5CFT4.Localization.BoundaryMatter
