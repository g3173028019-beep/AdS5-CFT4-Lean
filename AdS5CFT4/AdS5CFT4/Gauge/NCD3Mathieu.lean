import AdS5CFT4.Gauge.NCD3Response
/-! Actual radial change of variables in the selected static MR
noncommutative momentum equation. β=a²>0, u=e^{-z}/sqrt β,
φ(u)=e^{2z}χ(z). This produces modified Mathieu, including the
potential coefficient and sign from the original derivative, rather
than claiming the commutative AdS power-law asymptotic.
No connection-coefficient or full boundary-operator prescription. -/
noncomputable section
namespace AdS5CFT4.Gauge.NCD3
open Real
def radius(β z:ℝ):ℝ:=exp (-z)/sqrt β
def chi(β:ℝ)(φ:ℝ→ℝ)(z:ℝ):ℝ:=exp (-2*z)*φ (radius β z)
theorem radius_pos {β:ℝ}(bp:0<β)(z:ℝ):0<radius β z:=by unfold radius;positivity
theorem radius_jet(β z:ℝ):HasDerivAt (radius β) (-radius β z) z:=by
  unfold radius
  apply (((hasDerivAt_id' z).neg).exp.div_const (sqrt β)).congr_deriv
  simp [Pi.neg_apply];ring
theorem e2_jet(z:ℝ):HasDerivAt (fun x:ℝ=>exp (-2*x)) (-2*exp (-2*z)) z:=by
  apply (((hasDerivAt_id' z).const_mul (-2)).exp).congr_deriv
  ring
theorem chi_jet {β:ℝ}(bp:0<β){φ:ℝ→ℝ}(d:∀u,0<u→DifferentiableAt ℝ φ u)(z:ℝ):
    HasDerivAt (chi β φ) (exp (-2*z)*(-2*φ (radius β z)-radius β z*deriv φ (radius β z))) z:=by
  apply ((e2_jet z).fun_mul ((d _ (radius_pos bp z)).hasDerivAt.comp z (radius_jet β z))).congr_deriv
  simp only [Function.comp_apply];ring
theorem chi_second {β:ℝ}(bp:0<β){φ:ℝ→ℝ}(d:∀u,0<u→DifferentiableAt ℝ φ u)
    (d2:∀u,0<u→DifferentiableAt ℝ (deriv φ) u)(z:ℝ):
    HasDerivAt (deriv (chi β φ))
      (exp (-2*z)*(4*φ (radius β z)+5*radius β z*deriv φ (radius β z)+
        radius β z^2*deriv (deriv φ) (radius β z))) z:=by
  have e:deriv (chi β φ)=(fun x=>exp (-2*x)*(-2*φ (radius β x)-radius β x*deriv φ (radius β x))):=
    funext (fun x=>(chi_jet bp d x).deriv)
  rw [e]
  have A:=((d _ (radius_pos bp z)).hasDerivAt.comp z (radius_jet β z))
  have B:=((d2 _ (radius_pos bp z)).hasDerivAt.comp z (radius_jet β z))
  apply ((e2_jet z).fun_mul ((A.const_mul (-2)).sub ((radius_jet β z).fun_mul B))).congr_deriv
  simp only [Pi.sub_apply,Function.comp_apply];ring
theorem radius_potential {β:ℝ}(bp:0<β)(z:ℝ):
    1/(radius β z)^2+β^2*(radius β z)^2=2*β*cosh (2*z):=by
  unfold radius
  rw [Real.cosh_eq,div_pow,sq_sqrt bp.le,←exp_natCast_mul]
  norm_num
  rw [exp_neg]
  field_simp [bp.ne',(exp_pos _).ne'] <;>ring
theorem original_equivalence {β:ℝ}(bp:0<β){φ:ℝ→ℝ}
    (d:∀u,0<u→DifferentiableAt ℝ φ u)(d2:∀u,0<u→DifferentiableAt ℝ (deriv φ) u)(z k:ℝ):
    deriv (fun u=>u^5*deriv φ u) (radius β z)/(radius β z)^5-
      k^2*(1/(radius β z)^4+β^2)*φ (radius β z)=0 ↔
    deriv (deriv (chi β φ)) z-(4+2*k^2*β*cosh (2*z))*chi β φ z=0:=by
  let r:=radius β z
  have R:0<r:=radius_pos bp z
  have J:=((hasDerivAt_pow 5 r).fun_mul (d2 r R).hasDerivAt)
  change deriv (fun u=>u^5*deriv φ u) r/r^5-k^2*(1/r^4+β^2)*φ r=0 ↔ _
  rw [J.deriv,(chi_second bp d d2 z).deriv]
  have H:2*β*cosh (2*z)=1/r^2+β^2*r^2:=(radius_potential bp z).symm
  rw [show 4+2*k^2*β*cosh (2*z)=4+k^2*(2*β*cosh (2*z)) by ring,H]
  change _ ↔ exp (-2*z)*(4*φ r+5*r*deriv φ r+r^2*deriv (deriv φ) r)-
    (4+k^2*(1/r^2+β^2*r^2))*(exp (-2*z)*φ r)=0
  have E:exp (-2*z)*r^2*( (↑5*r^(5-1)*deriv φ r +r^5*deriv (deriv φ) r)/r^5-
    k^2*(1/r^4+β^2)*φ r)=exp (-2*z)*(4*φ r+5*r*deriv φ r+r^2*deriv (deriv φ) r)-
    (4+k^2*(1/r^2+β^2*r^2))*(exp (-2*z)*φ r):=by
    norm_num;field_simp [R.ne'] <;>ring
  rw [←E]
  exact (mul_eq_zero_iff_left (by positivity : exp (-2*z)*r^2≠0)).symm
#print axioms chi_second
#print axioms original_equivalence
end AdS5CFT4.Gauge.NCD3
