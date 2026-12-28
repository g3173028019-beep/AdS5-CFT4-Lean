import AdS5CFT4.Moduli.D3ShellDBIVariation
/-! Physical D3 source normalization of the genuine Israel jump.
The dimensionful IIB Newton relation, brane tension and magnetic
five-form flux quantum are physical inputs independent of the
extrinsic curvature. The source-free branches are already verified. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Israel
open Real Matrix MeasureTheory Set
open AdS5CFT4.Moduli.Probe4 (tension3)
open scoped Matrix BigOperators

theorem true_area_jump_product {H Q R:ℝ}(hp:0<H)(rp:0<R):
    angularArea H R*jumpSize H Q R=Real.pi^3*Q:=by
  have p:0<sqrt (sqrt H):=sqrt_pos.mpr (sqrt_pos.mpr hp)
  have s:(sqrt (sqrt H))^4=H:=by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hp.le]
  rw [measured_angularArea]
  unfold angularRadius jumpSize normal
  field_simp [hp.ne',rp.ne',p.ne']
  rw [s]
  ring

theorem physical_tension_charge {gs α G:ℝ}(gsp:0<gs)(ap:0<α)(N:ℕ)
    (iib:16*Real.pi*G=(2*Real.pi)^7*gs^2*α^4):
    8*Real.pi*G*(N:ℝ)*tension3 gs α=2*Real.pi^3*(4*Real.pi*gs*N*α^2):=by
  have g:G=8*Real.pi^6*gs^2*α^4:=by
    apply (mul_left_cancel₀ (show 16*Real.pi≠0 by positivity))
    linear_combination iib
  rw [g,tension3]
  field_simp [gsp.ne',ap.ne',Real.pi_ne_zero] <;>ring

theorem normalized_israel {h Q R gs α G:ℝ}(hn:0≤h)(qp:0<Q)(rp:0<R)(gsp:0<gs)(ap:0<α)
    (N:ℕ)(qrel:Q=4*Real.pi*gs*N*α^2)(iib:16*Real.pi*G=(2*Real.pi)^7*gs^2*α^4):
    junction h Q R= -(8*Real.pi*G) • sourceStress (tension3 gs α) (shellValue h Q R) R N:=by
  have hp:=shell_value_pos hn qp rp
  have M:=true_area_jump_product (Q:=Q) hp rp
  have H:=physical_tension_charge gsp ap N iib
  rw [←qrel] at H
  have ar:0<angularArea (shellValue h Q R) R:=by
    rw [measured_angularArea]
    unfold angularRadius;positivity
  rw [actual_israel h Q R hp rp,sourceStress,smul_smul]
  congr 1
  apply (mul_left_cancel₀ ar.ne')
  field_simp [ar.ne']
  linear_combination 2*M-H

/-- Literal outward magnetic RR integrated flux with the normal
derivative of the actual piecewise source warp. R itself is
excluded from the pointwise derivative data. -/
def shellMagnetic(gs h Q R r:ℝ):ℝ:=
  ∫ _:FiveSphere,(-r^5/gs)*deriv (shellH h Q R) r ∂sphereMeasure

theorem actual_inner_flux(gs h Q:ℝ){R r:ℝ}(hh:r<R):shellMagnetic gs h Q R r=0:=by
  have J:HasDerivAt (shellH h Q R) 0 r:=(radialWarp_inner_jet Q R r hh).const_add h
  simp [shellMagnetic,J.deriv]

theorem actual_outer_flux {gs:ℝ}(gsp:0<gs)(h Q:ℝ){R r:ℝ}(rp:0<R)(hh:R<r):
    shellMagnetic gs h Q R r=4*Real.pi^3*Q/gs:=by
  have J:HasDerivAt (shellH h Q R) (-4*Q/r^5) r:=(radialWarp_outer_jet Q rp hh).const_add h
  rw [shellMagnetic,J.deriv,integral_const,fiveSphere_area,smul_eq_mul]
  field_simp [gsp.ne',(rp.trans hh).ne']

theorem true_flux_quantization {gs α Q:ℝ}(gsp:0<gs)(N:ℕ)(qrel:Q=4*Real.pi*gs*N*α^2)
    (h:ℝ){R r:ℝ}(rp:0<R)(hh:R<r):
    shellMagnetic gs h Q R r=(2*Real.pi)^4*α^2*N:=by
  rw [actual_outer_flux gsp h Q rp hh,qrel]
  field_simp [gsp.ne'] <;>ring

#print axioms true_area_jump_product
#print axioms normalized_israel
#print axioms actual_inner_flux
#print axioms true_flux_quantization
end AdS5CFT4.Moduli.UniformShell.Israel
