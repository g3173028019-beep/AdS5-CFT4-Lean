import AdS5CFT4.SUSY.TwistSolitonTip
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Actual diagonal-S5 fibration pullback to fixed and wound
spatial D3 probes; arXiv:2405.03739 §3.4. The F5 potential here
uses the regular-tip C4 gauge, with the internal angular one-form
term contributing to the wound probe. The relative DBI–WZ sign
and common positive T3 factor are those of the BPS D3 branch.
This is a classical probe, not backreacted quantum moduli. -/
noncomputable section
open Real
namespace AdS5CFT4.SUSY.SpatialSoliton
def xRatio(L Q r:ℝ):ℝ:=(r0 L Q)^2/r^2
def φMetric(L Q r slope:ℝ):ℝ:=K L (r0 L Q) r+L^2*(A L Q r+slope)^2
/-- Real fibration: ∑μ_i²=1 implies the pulled-back angular
quadratic contribution is L²(A+slope)². -/
theorem fiber_pullback(L Q r slope:ℝ)(μ:Fin 3→ℝ)(H:∑i,μ i^2=1):
 ∑i,L^2*μ i^2*(A L Q r+slope)^2=L^2*(A L Q r+slope)^2:=by
 calc
  _=(∑i,μ i^2)*(L^2*(A L Q r+slope)^2):=by
   rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;ring
  _=_:=by rw [H,one_mul]
theorem positive_ratio{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q≤r):
 0<xRatio L Q r ∧ xRatio L Q r≤1:=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have E:0<r:=lt_of_lt_of_le H0 hr
 unfold xRatio
 exact ⟨div_pos (pow_pos H0 _) (pow_pos E _),
   (div_le_one (pow_pos E _)).mpr (pow_le_pow_left₀ H0.le hr _)⟩
theorem fixed_phi{L Q r:ℝ}(hL:0<L)(hr:0<r):
 φMetric L Q r 0=(r^2/L^2)*((1-xRatio L Q r)*(1+2*xRatio L Q r)):=by
 unfold φMetric K f A xRatio r0
 field_simp [hL.ne',hr.ne'] <;>ring
theorem wound_phi{L Q r:ℝ}(hL:0<L)(hr:0<r):
 φMetric L Q r Q=r^2/L^2:=by
 unfold φMetric K f A r0
 field_simp [hL.ne',hr.ne'] <;>ring
/-- Minus the determinant of the actual diagonal induced Lorentz
worldvolume metric. Its first three factors are −r²/L²,+r²/L²,+r²/L².
-/
def detD3(L Q r slope:ℝ):ℝ:=(r^2/L^2)^3*φMetric L Q r slope
def DBI(L Q r slope:ℝ):ℝ:=Real.sqrt (detD3 L Q r slope)
/-- The regular-tip primitive of the base F5 volume term and the
internal angular primitive Q³ L⁴ Σμ_i² dφ_i. On common angular
slope, their positive WZ readout is below. -/
def WZ(L Q r slope:ℝ):ℝ:=
 (r^4-(r0 L Q)^4)/L^4+Q^3*L^4*slope
/-- Base five-form coefficient is minus 4r³/L⁴ in the
ordered t,x1,x2,φ,r coordinates. The regular gauge primitive
really differentiates to this coefficient. -/
theorem base_primitive(L Q r:ℝ):
 HasDerivAt (fun t:ℝ=> -((t^4-(r0 L Q)^4)/L^4)) (-(4*r^3/L^4)) r:=by
 convert ((((hasDerivAt_id' r).pow 4).sub_const ((r0 L Q)^4)).div_const (L^4)).fun_neg using 1 <;>simp
lemma internal_primitive(L Q μ:ℝ):
 HasDerivAt (fun t:ℝ=>Q^3*L^4*t^2) (2*Q^3*L^4*μ) μ:=by
 convert ((hasDerivAt_id' μ).pow 2).const_mul (Q^3*L^4) using 1 <;>simp <;>ring
/-- The three d(μᵢ²) terms have zero total along a legitimate
sphere-tangent jet. Hence the fibration part of G5 proportional
to A dφ does not introduce a separate C4 primitive. -/
theorem primitive_tangent_cancel(L Q A0:ℝ)(μ dμ:Fin 3→ℝ)(H:∑i,μ i*dμ i=0):
 ∑i,Q^3*L^4*(2*μ i*dμ i)*A0=0:=by
 calc
  _=(2*Q^3*L^4*A0)*(∑i,μ i*dμ i):=by
   rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
  _=_:=by rw [H,mul_zero]
theorem WZ_pullback(L Q r slope:ℝ)(μ:Fin 3→ℝ)(H:∑i,μ i^2=1):
 (r^4-(r0 L Q)^4)/L^4+∑i,Q^3*L^4*μ i^2*slope=WZ L Q r slope:=by
 unfold WZ
 have E:∑i,Q^3*L^4*μ i^2*slope=(Q^3*L^4*slope)*(∑i,μ i^2):=by
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
 rw [E,H,mul_one]
def potential(L Q r slope:ℝ):ℝ:=DBI L Q r slope-WZ L Q r slope
theorem fixed_WZ{L Q r:ℝ}(hL:0<L)(hr:0<r):
 WZ L Q r 0=r^4/L^4*(1-(xRatio L Q r)^2):=by
 unfold WZ xRatio;field_simp [hL.ne',hr.ne'] <;>ring
theorem wound_WZ{L Q r:ℝ}(hL:0<L):WZ L Q r Q=r^4/L^4:=by
 unfold WZ r0;field_simp [hL.ne'] <;>ring
theorem det_fixed{L Q r:ℝ}(hL:0<L)(hr:0<r):
 detD3 L Q r 0=(r^4/L^4)^2*((1-xRatio L Q r)*(1+2*xRatio L Q r)):=by
 rw [detD3,fixed_phi hL hr]
 ring
theorem det_wound{L Q r:ℝ}(hL:0<L)(hr:0<r):
 detD3 L Q r Q=(r^4/L^4)^2:=by
 rw [detD3,wound_phi hL hr]
 ring
theorem fixed_potential{L Q r:ℝ}(hL:0<L)(hr:0<r):
 potential L Q r 0=r^4/L^4*
  (√((1-xRatio L Q r)*(1+2*xRatio L Q r))-(1-(xRatio L Q r)^2)):=by
 rw [potential,DBI,det_fixed hL hr,fixed_WZ hL hr,Real.sqrt_mul (sq_nonneg _),
     Real.sqrt_sq (by positivity)]
 ring
theorem lift_sign(x:ℝ)(h:0≤x)(H:x≤1):
 0≤√((1-x)*(1+2*x))-(1-x^2):=by
 have J:0≤1-x^2:=by nlinarith
 have K:0≤(1-x)*(1+2*x):=by positivity
 have E:=Real.sq_sqrt K
 have F:0≤x-x^4:=by
  have hx3:x^3≤1:=by simpa using pow_le_pow_left₀ h H 3
  have Q:=mul_nonneg h (sub_nonneg.mpr hx3)
  nlinarith
 have T:(1-x^2)^2≤(√((1-x)*(1+2*x)))^2:=by nlinarith
 nlinarith [Real.sqrt_nonneg ((1-x)*(1+2*x))]
theorem lift_strict(x:ℝ)(h:0<x)(H:x<1):
 0<√((1-x)*(1+2*x))-(1-x^2):=by
 have J:0≤1-x^2:=by nlinarith
 have K:0≤(1-x)*(1+2*x):=by positivity
 have E:=Real.sq_sqrt K
 have F:0<x-x^4:=by
  have hx3:x^3<1:=by exact (pow_lt_one₀ h.le H (by decide))
  nlinarith only [mul_pos h (sub_pos.mpr hx3)]
 have T:(1-x^2)^2<(√((1-x)*(1+2*x)))^2:=by nlinarith
 nlinarith [Real.sqrt_nonneg ((1-x)*(1+2*x))]
theorem fixed_lifted{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r):
 0<potential L Q r 0:=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have HR:=lt_trans H0 hr
 have hX:0<xRatio L Q r:=(positive_ratio hL hQ hr.le).1
 have HX:xRatio L Q r<1:=(div_lt_one (pow_pos HR _)).mpr (pow_lt_pow_left₀ hr H0.le (by decide))
 rw [fixed_potential hL HR]
 exact mul_pos (by positivity) (lift_strict _ hX HX)
theorem flat_wound{L Q r:ℝ}(hL:0<L)(hr:0<r):potential L Q r Q=0:=by
 rw [potential,DBI,det_wound hL hr,wound_WZ hL,Real.sqrt_sq (by positivity),sub_self]
/-- The internal slope Q closes only after a multiple of three
turns when QR=1/3; this is a true global phase, not a freely chosen
continuous winding. At a generic nonzero internal complex coordinate
the phase must be exactly 1. -/
theorem wound_closure(n:ℕ):Complex.exp (2*π*Complex.I*(n:ℂ)/3)=1 ↔ 3∣n:=by
 exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k:=n) (N:=3) (by decide)
#print axioms fiber_pullback
#print axioms fixed_potential
#print axioms fixed_lifted
#print axioms flat_wound
#print axioms wound_closure
end AdS5CFT4.SUSY.SpatialSoliton
