import AdS5CFT4.Localization.BlackStringThermal
/-! # The α′³ contribution to the strong-coupling equation of state
The weak reference is the independent thermal Bose/Fermi momentum gas.
All free energies are densities and are compared at the same T. The left
side contains exactly the classical term plus the first effective-action
insertion, not an exact all-coupling free energy. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BlackStringDictionary
open BlackStringThermal IIBR4Constant AdS5CFT4.Moduli AdS5CFT4.Moduli.Black

def lam (gs : ℝ) (N : ℕ) := 4*π*gs*(N:ℝ)
def free (N : ℕ) (T : ℝ) := -Gas.freeEnergyDensity ((N:ℝ)^2) T/3
def firstRelative (l : ℝ) := 15*zeta 3/(8*l*sqrt l)

theorem lambda_factor {α L l : ℝ} (hα : 0<α) (hL : 0<L) (rel : L^4=l*α^2) :
    15*gamma α/L^6 = firstRelative l := by
  have el : l=L^4/α^2 := (eq_div_iff (pow_ne_zero 2 hα.ne')).2 rel.symm
  have S : sqrt (L^4/α^2)=L^2/α := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2;field_simp [hα.ne'] <;>ring
  rw [firstRelative,el,S,gamma]
  field_simp [hL.ne',hα.ne'] <;>ring

theorem pressure {gs α L G10 G5 H r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hH : 0<H) (hr : 0<r) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*π)^4*α^2*N)
    (iib : 16*π*G10 = (2*π)^7*gs^2*α^4)
    (reduced : EHZeroModeMatches L G10 G5) :
    classical L G5 (hawkingT L H)+deltaF α L H G5 =
    -(π^2/8)*(N:ℝ)^2*(hawkingT L H)^4*(1+firstRelative (lam gs N)) := by
  have norm := D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  have flux := (quantized_flux_iff_charge hg hr 1 (L^4) N).mp quantized
  have temp : 0<hawkingT L H := by unfold hawkingT;positivity
  have C : classical L G5 (hawkingT L H)= -(π^2/8)*(N:ℝ)^2*(hawkingT L H)^4 := by
    calc
      _ = -π^2/2*(π*L^3/(8*G5))*(hawkingT L H)^4 := by rw [classical_exact hL temp];field_simp [h5.ne'] <;>ring
      _ = _ := by rw [norm];ring
  rw [measured_ratio hL hH,C,lambda_factor hα hL (show L^4=lam gs N*α^2 from flux)];ring

theorem gas_ratio {gs α L G10 G5 H r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hH : 0<H) (hr : 0<r) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*π)^4*α^2*N)
    (iib : 16*π*G10 = (2*π)^7*gs^2*α^4) (reduced : EHZeroModeMatches L G10 G5) :
    classical L G5 (hawkingT L H)+deltaF α L H G5 =
      free N (hawkingT L H)*(3/4+45*zeta 3/(32*lam gs N*sqrt (lam gs N))) := by
  rw [pressure hg hα hL h10 h5 hH hr N quantized iib reduced,free,
    Gas.free_density (show 0<hawkingT L H by unfold hawkingT;positivity),firstRelative]
  ring

#print axioms pressure
#print axioms gas_ratio
end AdS5CFT4.Localization.BlackStringDictionary
