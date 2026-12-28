import AdS5CFT4.Gauge.RNVectorCompact

/-! # Re-differentiate the genuine ingoing solution
The screened canonical momentum K=(h ∂ₓA−λA)/x obeys the Maxwell
equation after the *actual* momentum constraint was used:
∂ₓK=λ∂ₓA/x+12κx³A. The finite charge term has not been put in by
analogy with probe Maxwell theory. This first-order pair is regular at
the future horizon and has no division by the frequency. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory
open BulkSound (extn)
open ShearVolterra (Seg)
open scoped Topology
def dA (p:Params) (l:ℂ) (x:ℝ):=(-2*beta p*x:ℝ)*Y p l x+(U p x:ℂ)*extn (slope p l) x
private theorem du (p:Params) (x:ℝ):HasDerivAt (fun z:ℝ=>(U p z:ℂ)) ((-2*beta p*x:ℝ):ℂ) x:=by
  have d:HasDerivAt (U p) (-2*beta p*x) x:=by
    apply ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).const_mul (beta p))).congr_deriv;ring
  exact d.ofReal_comp
theorem potential_deriv (p:Params) (l:ℂ) (x:ℝ):HasDerivAt (A p l) (dA p l x) x:=(du p x).mul (dY p l x)
private theorem static_deriv (p:Params) (x:ℝ):
    HasDerivAt (fun t:ℝ=>(-2*beta p*h p t:ℝ)) (12*p.k*x^3*U p x) x:=by
  have q:=((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 4).const_mul (1+p.k))).add (((hasDerivAt_id' x).pow 6).const_mul p.k)).const_mul (-2*beta p))
  convert q using 1
  · funext t;simp only [h,Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
  · unfold U beta
    have z:1+p.k≠0:=by linarith [p.lo]
    norm_num1;field_simp [z];ring

theorem flux_eq (p:Params) {l:ℂ} (hg:good p l) (x:Seg) (px:0<(x:ℝ)):
    K p l x=((h p x:ℂ)*dA p l x-l*A p l x)/(x:ℂ):=by
  have u:(U p x:ℂ)≠0:=ofReal_ne_zero.mpr (exterior p x.property).1.ne'
  have t:(x:ℂ)≠0:=ofReal_ne_zero.mpr px.ne'
  have e:=radial p hg x px
  unfold K dA A;push_cast;field_simp [u,t];linear_combination -e

theorem flux_deriv (p:Params) {l:ℂ} (hg:good p l) (x:Seg) (px:0<(x:ℝ)):
    HasDerivAt (K p l) (l*dA p l x/(x:ℂ)+12*(p.k:ℂ)*(x:ℂ)^3*A p l x) (x:ℝ):=by
  have u:(U p x:ℂ)≠0:=ofReal_ne_zero.mpr (exterior p x.property).1.ne'
  have t:(x:ℂ)≠0:=ofReal_ne_zero.mpr px.ne'
  have d:=(((static_deriv p x).ofReal_comp.mul (dY p l x)).sub (((dZ p l px x.property.2).const_mul l).fun_div (du p x) u))
  apply d.congr_deriv
  rw [g_val];unfold dA A;push_cast;field_simp [u,t]
  linear_combination (-2*(beta p:ℂ)*(x:ℂ))*radial p hg x px

/-- Imaginary canonical flux: the self-adjoint real mass potential
cancels instead of being dropped. λ=−iΩL²/H on the physical axis. -/
def power (p:Params) (l:ℂ) (x:ℝ):=(star (A p l x)*K p l x).im
private theorem conserve {x F M w:ℝ} (px:0<x) (A D K:ℂ)
    (eq:K=((F:ℂ)*D-(-I*w)*A)/(x:ℂ)):
    (star D*K+star A*((-I*w)*D/(x:ℂ)+(M:ℂ)*A)).im=0:=by
  rw [eq];simp [Complex.mul_im,Complex.mul_re,Complex.div_re,Complex.div_im,Complex.normSq_ofReal]
  field_simp [px.ne'];ring

theorem power_deriv (p:Params) {w:ℝ} (hg:good p (-I*w)) (x:Seg) (px:0<(x:ℝ)):
    HasDerivAt (power p (-I*w)) 0 (x:ℝ):=by
  have d:=potential_deriv p (-I*w) x
  have c:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (x:ℝ) d
  apply (imCLM.hasFDerivAt.comp_hasDerivAt (x:ℝ) (c.mul (flux_deriv p hg x px))).congr_deriv
  have a:=conserve (M:=12*p.k*(x:ℝ)^3) px (A p (-I*w) x) (dA p (-I*w) x) (K p (-I*w) x) (flux_eq p hg x px)
  push_cast at a;exact a
#print axioms flux_deriv
#print axioms power_deriv
end AdS5CFT4.Gauge.RNVector.Hot
