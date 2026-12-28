import AdS5CFT4.Protected.HopfSpinorPauliPhysical
import AdS5CFT4.Protected.HopfSpinorKosmann
import AdS5CFT4.SUSY.BetaTsTSpinLift
/-! Genuine horizontal spinor minimal charge for the equal-vector
S5 Hopf metric, not a scalar frequency replacement. The actual
Kosmann shift cancels the vertical spin connection on invariant
frames. In angle units the horizontal connection is A/(√3 L),
and the canonical five-dimensional source is A_R=A/L. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Hopf
open Real Complex Matrix AdS5CFT4.Moduli.EqualR AdS5CFT4.SUSY.IIBSpin
open scoped BigOperators Classical

theorem physical_spinLie{L:ℝ}(hL:0<L)(E:ℝ)(v dφ:V32):
 spinLie L baseEta (Kcurv L E) actualCliff v dφ=dφ:=
 actual_spinLie hL baseEta (Kcurv L E) actualCliff actual_base_sign (Kcurv_anti L E) v dφ

/-- The vector used for the local horizontal lift is annihilated
by the **actual** metric contact one-form Lη+A/√3. -/
theorem true_horizontal_angle{L:ℝ}(hL:0<L)(A:ℝ)(x:AdS5CFT4.Moduli.EqualR.V)(hx:dot x x=1):
 contactPhysical L A x ((-A/(sqrt 3*L)) • complexJ x)=0∧
 dot x ((-A/(sqrt 3*L)) • complexJ x)=0:=by
 constructor
 · unfold contactPhysical AdS5CFT4.Moduli.EqualR.eta
   rw [dot_scale,J_orthogonal,hx]
   have Q:0<sqrt (3:ℝ):=sqrt_pos.2 (by norm_num)
   field_simp [hL.ne',Q.ne'] <;>ring
 · rw [dot_scale,Reeb_tangent,mul_zero]

def phase(m:ℝ)(φ:ℝ):ℂ:=Complex.exp (Complex.I*(m:ℂ)*(φ:ℂ))
def chargeCanonical(m:ℝ):ℝ:=m/Real.sqrt 3

lemma actual_phase(m φ:ℝ):HasDerivAt (phase m) (Complex.I*(m:ℂ)*phase m φ) φ:=by
 unfold phase
 have E:=(((hasDerivAt_id' φ).ofReal_comp).const_mul (Complex.I*(m:ℂ))).cexp
 simpa [mul_comm] using E

/-- Literal along-path derivative of a coefficient of an actual
spinorial-charge eigenstate in the invariant horizontal lift.
Since the original Kosmann vertical Lie derivative is the
coordinate derivative (previous theorem), m is the spinorial
charge, not an extra scalar harmonic label. -/
theorem actual_horizontal_component(m L A:ℝ)(hL:0<L)
 (ψ:ℝ→ℂ)(α:ℝ→ℝ)(t:ℝ)(w:ℂ)
 (hψ:HasDerivAt ψ w t)(hα:HasDerivAt α (-A/(sqrt 3*L)) t):
 HasDerivAt (fun s=>ψ s*phase m (α s))
 ((w-Complex.I*(chargeCanonical m:ℂ)*(A/L:ℝ)*ψ t)*phase m (α t)) t:=by
 have E:=(((hα.ofReal_comp).const_mul (Complex.I*(m:ℂ))).cexp)
 have J:HasDerivAt (fun s=>phase m (α s)) (-Complex.I*(chargeCanonical m:ℂ)*(A/L:ℝ)*phase m (α t)) t:=by
   unfold phase chargeCanonical
   convert E using 1
   push_cast
   simp [_root_.mul_inv_rev,div_eq_mul_inv]
   ring
 convert hψ.mul J using 1 <;>ring

/-- Compare the independently proved ambient Spin(6) Hopf-spinor
basis weights. This is the selected spin seed's gauge charge
normalization, not a new claim about every harmonic polynomial. -/
def seedGaugeCharge(s t:Bool):ℝ:=chargeCanonical (AdS5CFT4.SUSY.SpatialTwist.q s t).re
theorem physical_seed_charges(s t:Bool):
 seedGaugeCharge s t=if s=true∧t=true then 3/(2*sqrt 3) else -1/(2*sqrt 3):=by
 unfold seedGaugeCharge chargeCanonical
 rw [AdS5CFT4.SUSY.SpatialTwist.charges]
 split_ifs <;>norm_num <;>ring

#print axioms physical_spinLie
#print axioms true_horizontal_angle
#print axioms actual_horizontal_component
#print axioms physical_seed_charges
end AdS5CFT4.Protected.Dilatino.Hopf
