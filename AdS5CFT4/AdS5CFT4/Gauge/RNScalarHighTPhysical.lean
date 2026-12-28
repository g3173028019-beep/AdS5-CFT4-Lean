import AdS5CFT4.Gauge.RNScalarHighTBound
import AdS5CFT4.Gauge.RNScalarExterior
import AdS5CFT4.Gauge.RNScalar20PrimeMass
import AdS5CFT4.Gauge.RNScalarEqualSTU
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Actual RN exterior to the dimensionless weak-charge quadratic
bound. Use x=H/u and the BF-saturated scalar f(u)=Y(x)/u².
The original lapse, regular gauge potential, scalar measure and
actual derivatives induce the exact finite radial action. The
mass term and cross derivative combine by a true fixed-edge
integration by parts. No UV asymptotic cut extrapolation is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Set Filter MeasureTheory
open scoped Interval Topology
open AdS5CFT4.Moduli.Charge
def eCharge (L H a:ℝ):ℝ:=a^2*L^2/(3*H^6)
theorem e_nonneg {L H a:ℝ} (hp:0<H):0≤eCharge L H a:=by unfold eCharge;positivity
theorem scaledF {L H x a:ℝ} (lp:0<L) (hp:0<H) (xp:0<x):
    exteriorF L H a (H/x)=H^2/(L^2*x^2)*blackWeight (eCharge L H a) x:=by
  unfold exteriorF blackF horizonM blackWeight eCharge
  field_simp [lp.ne',hp.ne',xp.ne'] <;>ring
theorem scaledA {L H x a:ℝ} (lp:0<L) (hp:0<H) (xp:0<x):
    Aphys L H a (H/x)=a/(L*H^2)*(1-x^2):=by
  unfold Aphys phi
  field_simp [lp.ne',hp.ne',xp.ne'] <;>ring
theorem weak_exterior_pos {L H a u:ℝ} (lp:0<L) (hp:0<H) (hu:H<u) (e1:eCharge L H a<1):
    0<exteriorF L H a u:=by
  have U:0<u:=hp.trans hu
  let x:=H/u
  have xp:0<x:=div_pos hp U
  have xl:x<1:=(div_lt_one U).mpr hu
  have E:H/x=u:=by unfold x;field_simp [hp.ne',U.ne']
  rw [←E,scaledF lp hp xp]
  exact mul_pos (by positivity) (blackWeight_pos (e_nonneg hp) e1 ⟨xp,xl⟩)
def invRadius (H x:ℝ):ℝ:=H/x
def testCore (H:ℝ) (Y:ℝ→ℝ) (u:ℝ):ℝ:=Y (H/u)/u^2
def testCoreD (H:ℝ) (Y DY:ℝ→ℝ) (u:ℝ):ℝ:= -H*DY (H/u)/u^4-2*Y (H/u)/u^3
theorem invRadius_jet {H x:ℝ} (xp:0<x):HasDerivAt (invRadius H) (-H/x^2) x:=by
  unfold invRadius
  apply ((hasDerivAt_const x H).fun_div (hasDerivAt_id' x) xp.ne').congr_deriv
  ring
theorem testCore_jet {H u d:ℝ} (up:0<u) {Y:ℝ→ℝ} (D:HasDerivAt Y d (H/u)):
    HasDerivAt (testCore H Y) (-H*d/u^4-2*Y (H/u)/u^3) u:=by
  have A:HasDerivAt (fun r:ℝ=>H/r) (-H/u^2) u:=invRadius_jet up
  unfold testCore
  apply ((D.comp u A).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero _ up.ne')).congr_deriv
  simp only [Function.comp_apply]
  field_simp [up.ne'] <;>ring
theorem scaled_core {H x:ℝ} (hp:0<H) (xp:0<x) (Y DY:ℝ→ℝ):
    testCore H Y (invRadius H x)=x^2/H^2*Y x ∧
    testCoreD H Y DY (invRadius H x)= -x^3/H^3*(2*Y x+x*DY x):=by
  have E:H/(H/x)=x:=by field_simp [hp.ne',xp.ne']
  unfold testCore testCoreD invRadius
  rw [E]
  constructor <;>field_simp [hp.ne',xp.ne'] <;>ring
def bareDimensionless(e q x y dy:ℝ):ℝ:=
  blackWeight e x/x*(2*y+x*dy)^2-4/x*y^2-
    3*e*q^2*x*(1-x^2)^2/blackWeight e x*y^2
theorem actual_scaled_density {L H a x:ℝ} (lp:0<L) (hp:0<H) (h:x∈Ioo (0:ℝ) 1)
    (e1:eCharge L H a<1) (q:ℝ) (Y DY:ℝ→ℝ):
    radialDensity L H a q (massSquared L) (invRadius H x) (testCore H Y (invRadius H x))
      (testCoreD H Y DY (invRadius H x))*(H/x^2)=
      bareDimensionless (eCharge L H a) q x (Y x) (DY x)/L^5:=by
  have ⟨A,B⟩:=scaled_core hp h.1 Y DY
  rw [A,B]
  unfold radialDensity invRadius
  rw [scaledF lp hp h.1,scaledA lp hp h.1]
  unfold bareDimensionless massSquared
  have P:0<blackWeight (eCharge L H a) x:=blackWeight_pos (e_nonneg hp) e1 h
  unfold eCharge
  field_simp [lp.ne',hp.ne',h.1.ne',P.ne'] <;>ring
def weightD(e x:ℝ):ℝ:= -4*(1+e)*x^3+6*e*x^5
theorem blackWeight_jet (e x:ℝ):HasDerivAt (blackWeight e) (weightD e x) x:=by
  unfold blackWeight weightD
  apply ((((hasDerivAt_pow 4 x).const_mul (1+e)).const_sub 1).fun_add ((hasDerivAt_pow 6 x).const_mul e)).congr_deriv
  ring
theorem integrated_identity {e q x:ℝ} (xp:0<x) (bp:blackWeight e x≠0) (y dy:ℝ):
    bareDimensionless e q x y dy=chargeDensity e q x y dy+
      (2*weightD e x*y^2+4*blackWeight e x*y*dy):=by
  unfold bareDimensionless chargeDensity weightD
  field_simp [xp.ne',bp]
  unfold blackWeight
  ring
theorem bare_charge_integral {e q l r:ℝ} (l0:0<l) (hl:l≤r) {Y DY:ℝ→ℝ}
    (yl:Y l=0) (yr:Y r=0) (C:ContinuousOn Y (Icc l r)) (CD:ContinuousOn DY (Icc l r))
    (D:∀x∈Ioo l r,HasDerivAt Y (DY x) x) (e0:0≤e) (e1:e<1) (r1:r<1):
    (∫x in l..r,bareDimensionless e q x (Y x) (DY x))=
      ∫x in l..r,chargeDensity e q x (Y x) (DY x):=by
  let W:=fun x:ℝ=>2*weightD e x*(Y x)^2+4*blackWeight e x*Y x*DY x
  have Wc:ContinuousOn W (Icc l r):=by unfold W weightD blackWeight;fun_prop
  have H:ContinuousOn (fun x=>2*blackWeight e x*(Y x)^2) (Icc l r):=by
    exact ((show Continuous (blackWeight e) by unfold blackWeight;fun_prop).continuousOn.const_mul 2).mul (C.pow 2)
  have J(x:ℝ)(hx:x∈Ioo l r):HasDerivAt (fun s=>2*blackWeight e s*(Y s)^2) (W x) x:=by
    unfold W
    apply (((blackWeight_jet e x).const_mul 2).fun_mul ((D x hx).pow 2)).congr_deriv
    simp only [Pi.pow_apply]
    ring
  have I(c:ℝ→ℝ)(hc:ContinuousOn c (Icc l r)):IntervalIntegrable c volume l r:=by
    rw [←uIcc_of_le hl] at hc;exact hc.intervalIntegrable
  have W0:(∫x in l..r,W x)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl H J (I W Wc),yl,yr]
    ring
  have Qc:ContinuousOn (fun x=>chargeDensity e q x (Y x) (DY x)) (Icc l r):=by
    have P:ContinuousOn (blackWeight e) (Icc l r):=by unfold blackWeight;fun_prop
    have X:ContinuousOn (fun x:ℝ=>x) (Icc l r):=continuous_id.continuousOn
    have V:ContinuousOn (fun x:ℝ=>(1-x^2)^2) (Icc l r):=(continuousOn_const.sub (X.pow 2)).pow 2
    have Z:ContinuousOn (fun x:ℝ=>3*e*q^2*x*(1-x^2)^2/blackWeight e x) (Icc l r):=
      ((X.const_mul (3*e*q^2)).mul V).div P (fun x hx=>(blackWeight_pos e0 e1 ⟨l0.trans_le hx.1,hx.2.trans_lt r1⟩).ne')
    unfold chargeDensity
    exact ((X.mul P).mul (CD.pow 2)).add ((((X.pow 3).const_mul (4*(1+e))).sub ((X.pow 5).const_mul (8*e))).sub Z |>.mul (C.pow 2))
  have E:∀x∈uIcc l r,bareDimensionless e q x (Y x) (DY x)=chargeDensity e q x (Y x) (DY x)+W x:=by
    intro x hx
    rw [uIcc_of_le hl] at hx
    exact integrated_identity (l0.trans_le hx.1) (blackWeight_pos e0 e1 ⟨l0.trans_le hx.1,hx.2.trans_lt r1⟩).ne' (Y x) (DY x)
  rw [intervalIntegral.integral_congr E,
    intervalIntegral.integral_add (I _ Qc) (I W Wc),W0,add_zero]
#print axioms actual_scaled_density
#print axioms bare_charge_integral
end AdS5CFT4.Gauge.RNScalar

