import AdS5CFT4.Protected.HopfCPVolume
import AdS5CFT4.Protected.HopfDualHFlux
import AdS5CFT4.Moduli.D3Flux
import AdS5CFT4.SUSY.BetaTsTNeutral

/-! Selected magnetic Page flux and absence of ordinary
Hopf-invariant supergravity supersymmetry. Physical inputs:
(1) IIB magnetic F₅ on unit S⁵ = (4 L⁴/g_s) η∧vol_FS;
(2) RR Buscher/Page rule F₄′=(1/√α′)ι_{∂ψ}F₅ for angular
coordinates of period 2π in the flux units here;
(3) invariant spinors under T-dual isometry are selected by
the lifted Spin(6) generator (ordinary supergravity sector).
We use the independent original D3 radial flux and CP² measured
Kähler form. No full IIA EOM, dual RR electric six-form, global
Page patching, nonperturbative winding spinors, or full quantum
T-duality claimed. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real MeasureTheory Matrix
open AdS5CFT4.Protected.Witten (E)

def dualPageFour(gs L α:ℝ):ℝ:=∫x:E 4,(4*L^4/(gs*sqrt α))*kahlerVolume (chartCoords x)
def IIAFourQuantum(α:ℝ):ℝ:=(2*π)^3*α*sqrt α
def IIBFiveQuantum(α:ℝ):ℝ:=(2*π)^4*α^2
theorem actual_dual_pageFour(gs L α:ℝ):dualPageFour gs L α=(4*L^4/(gs*sqrt α))*(π^2/2):=by
  rw [dualPageFour,integral_const_mul];change _*cp2Volume=_
  rw [actual_cp2_volume]

theorem RR_charge_unchanged(gs L α r:ℝ)(hg:0<gs)(hL:0<L)(hα:0<α)(hr:0<r):
    dualPageFour gs L α/IIAFourQuantum α=
      AdS5CFT4.Moduli.magneticFiveFlux gs 0 (L^4) r/IIBFiveQuantum α:=by
  rw [actual_dual_pageFour,AdS5CFT4.Moduli.integrated_five_flux gs 0 (L^4) hr]
  unfold IIAFourQuantum IIBFiveQuantum
  have H:=sq_sqrt hα.le
  field_simp [hg.ne',hα.ne',pi_ne_zero,(sqrt_pos.mpr hα).ne']
  ring_nf
  rw [H]

theorem actual_dual_D4_charge(gs L α r:ℝ)(hg:0<gs)(hL:0<L)(hα:0<α)(hr:0<r)(N:ℕ)
    (hflux:L^4=4*π*gs*N*α^2):dualPageFour gs L α/IIAFourQuantum α=N:=by
  rw [RR_charge_unchanged gs L α r hg hL hα hr]
  have H:AdS5CFT4.Moduli.magneticFiveFlux gs 0 (L^4) r=(2*π)^4*α^2*N:=
    (AdS5CFT4.Moduli.quantized_flux_iff_charge hg hr 0 (L^4) N).mpr hflux
  rw [H,IIBFiveQuantum];field_simp [hα.ne',pi_ne_zero]

/-- The exact same three-real-plane Hopf rotation used in the
geometry has the already independently measured half-angle
ambient spin representation. This selected positive chiral
module has no nontrivial vector in its neutral subspace. Its
complex conjugate has no zero weight either. -/
theorem no_neutral_Hopf_spinor(v:AdS5CFT4.SUSY.IIBSpin.V4):
    AdS5CFT4.SUSY.BetaSUSY.diagonal *ᵥ v=0↔v=0:=
  AdS5CFT4.SUSY.BetaSUSY.diagonal_zero_iff v
#print axioms actual_dual_pageFour
#print axioms RR_charge_unchanged
#print axioms actual_dual_D4_charge
#print axioms no_neutral_Hopf_spinor
end AdS5CFT4.Protected.HopfT
