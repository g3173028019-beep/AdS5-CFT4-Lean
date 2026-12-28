import AdS5CFT4.Gauge.ModularBlackFrame
import AdS5CFT4.Localization.BlackStringThermal
import AdS5CFT4.Localization.IIBR4Constant
/-! Fixed-boundary-temperature first-order correction from the
actual 10d IIB Weyl^4 contraction and integrated black D3
background already derived in Localization.BlackStringThermal.
Replace tree coefficient by the protected unprimitive E_{3/2}
in STRICT Einstein frame; this is the named higher-derivative
IIB effective-action input. Other string corrections and
quantum massless thermal determinants are NOT included. -/
noncomputable section
namespace AdS5CFT4.Gauge.ModularBlack
open Real Filter Set MeasureTheory UpperHalfPlane AdS5CFT4.Moduli.Black
open AdS5CFT4.Localization.IIBR4Lattice (E modular)
open AdS5CFT4.Localization.BlackStringThermal (volumeDensity exterior_int classical classical_exact stationary)
open AdS5CFT4.Localization.BlackStringInvariant (W)
open scoped MatrixGroups UpperHalfPlane
def modularGamma(α:ℝ)(τ:ℍ):ℝ:=α^3*E τ/16
def modularDeltaF(α L H G:ℝ)(τ:ℍ):ℝ:=
    -(modularGamma α τ)/(16*π*G)*(∫r in Ioi H,volumeDensity L H r*W L H r)
def relative(α L:ℝ)(τ:ℍ):ℝ:=15*modularGamma α τ/L^6
theorem actual_modular_action {α L H G:ℝ}(hL:0<L)(hH:0<H)(τ:ℍ):
    modularDeltaF α L H G τ=classical L G (hawkingT L H)*relative α L τ:=by
  have T:0<hawkingT L H:=by unfold hawkingT;positivity
  rw [modularDeltaF,exterior_int hL hH,classical_exact hL T,relative,hawkingT]
  field_simp [hL.ne',pi_ne_zero]
  <;>ring
theorem modular_invariant(α L H G:ℝ)(A:SL(2,ℤ))(τ:ℍ):
    modularDeltaF α L H G (A • τ)=modularDeltaF α L H G τ:=by
  unfold modularDeltaF modularGamma
  rw [modular A τ]
def colorRadius(N:ℕ):ℝ:=4*π*N
def relativeN(N:ℕ)(τ:ℍ):ℝ:=15*E τ/(16*colorRadius N*sqrt (colorRadius N))
theorem measured_radius_ratio {α L:ℝ}(hα:0<α)(hL:0<L)(N:ℕ)
    (charge:L^4=colorRadius N*α^2)(τ:ℍ):
    relative α L τ=relativeN N τ:=by
  have Q:colorRadius N=(L^2/α)^2:=by
    field_simp [hα.ne']
    nlinarith only [charge]
  rw [relativeN,Q,sqrt_sq (by positivity),relative,modularGamma]
  field_simp [hα.ne',hL.ne']
theorem actual_color_free {L H G:ℝ}(hL:0<L)(hH:0<H)(hG:0<G)
    (N:ℕ)(normal:π*L^3/(8*G)=(N:ℝ)^2/4):
    classical L G (hawkingT L H)= -π^2*(N:ℝ)^2*(hawkingT L H)^4/8:=by
  have T:0<hawkingT L H:=by unfold hawkingT;positivity
  rw [classical_exact hL T]
  linear_combination -π^2*(hawkingT L H)^4/2*normal
theorem physical_modular_free {α L H G:ℝ}(hα:0<α)(hL:0<L)(hH:0<H)(hG:0<G)
    (N:ℕ)(charge:L^4=colorRadius N*α^2)(normal:π*L^3/(8*G)=(N:ℝ)^2/4)(τ:ℍ):
    modularDeltaF α L H G τ= -π^2*(N:ℝ)^2*(hawkingT L H)^4/8*relativeN N τ:=by
  rw [actual_modular_action hL hH,actual_color_free hL hH hG N normal,measured_radius_ratio hα hL N charge]
#print axioms actual_modular_action
#print axioms modular_invariant
#print axioms physical_modular_free
end AdS5CFT4.Gauge.ModularBlack
