import AdS5CFT4.Protected.GlobalCoulombMetric
import AdS5CFT4.Protected.GlobalCoulombEnergy
/-! Solve the genuine static electric Gauss constraint for the
single ground-mode charge source. c=g5², dimensionful, and Q is
total charge in the same unit SO(2) convention as the KK vertex.
Only the longitudinal, spherically symmetric constrained electric
piece is included, not the dynamical transverse exchange. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoulomb
open Real MeasureTheory
open scoped Interval

def maxwellWeight(L c x:ℝ):ℝ:=angularArea*(-(dens L x*inv L x 0 0*inv L x 1 1))/c
def field(L c Q:ℝ)(n:ℕ)(x:ℝ):ℝ:=c*Q*flux n x/(2*angularArea*L*x^2)
def displacement(L c Q:ℝ)(n:ℕ)(x:ℝ):ℝ:=maxwellWeight L c x*field L c Q n x
def electricDensity(L c Q:ℝ)(n:ℕ)(x:ℝ):ℝ:=maxwellWeight L c x*(field L c Q n x)^2/2

lemma area_pos:0<angularArea:=by unfold angularArea;positivity

lemma actual_weight{L c x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1):
 maxwellWeight L c x=2*angularArea*L*x^2/c:=by
 unfold maxwellWeight
 rw [(inverse_weights hL hx h1).2];ring

theorem physical_gauss_flux{L c x:ℝ}(hL:0<L)(hc:0<c)(hx:0<x)(h1:x<1)(Q:ℝ)(n:ℕ):
 displacement L c Q n x=Q*flux n x:=by
 unfold displacement field
 rw [actual_weight hL hx h1]
 field_simp [hL.ne',hc.ne',hx.ne',area_pos.ne'] <;>ring

theorem actual_gauss_row{L c x:ℝ}(hL:0<L)(hc:0<c)(hx:0<x)(h1:x<1)(Q:ℝ)(n:ℕ):
 HasDerivAt (displacement L c Q n) (Q*source L n x) x:=by
 rw [actual_KG_charge hL hx h1]
 apply ((actual_flux_derivative n x).const_mul Q).congr_of_eventuallyEq
 filter_upwards [Ioo_mem_nhds hx h1] with y hy
 exact physical_gauss_flux hL hc hy.1 hy.2 Q n

theorem physical_electric_density{L c x:ℝ}(hL:0<L)(hc:0<c)(hx:0<x)(h1:x<1)(Q:ℝ)(n:ℕ):
 electricDensity L c Q n x=(c*Q^2/(2*angularArea*L))*energyDensity n x:=by
 unfold electricDensity field energyDensity
 rw [actual_weight hL hx h1,←origin_regular]
 field_simp [hL.ne',hc.ne',hx.ne',area_pos.ne'] <;>ring

theorem physical_electric_energy{L c:ℝ}(hL:0<L)(hc:0<c)(Q:ℝ)(n:ℕ):
 (∫ x in (0:ℝ)..1,electricDensity L c Q n x)=
 (c*Q^2/(2*angularArea*L))*(((n:ℝ)+1)^2/(2*(2*(n:ℝ)+3))):=by
 rw [←actual_electric_integral,←intervalIntegral.integral_const_mul]
 apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
 intro x h
 exact physical_electric_density hL hc h.1 h.2 Q n

#print axioms actual_gauss_row
#print axioms physical_electric_energy
end AdS5CFT4.Protected.GlobalCoulomb
