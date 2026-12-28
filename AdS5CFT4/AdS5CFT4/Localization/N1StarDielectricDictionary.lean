import AdS5CFT4.Localization.N1StarD5Flux
import AdS5CFT4.Localization.N1StarD5Potential
/-! # Selected real D5 dielectric polarization, physical radius
The primary source defines complex coordinates z=(x+iy)/√2 in
Eq.33 and the chiral normalization φ=z/(2πα') in Eq.72, so the
real transverse spherical radius is R=2√2 πα'|φ|. Applying the
independently supplied cubic and quadratic G3/SUSY terms to the
already derived quartic gives the selected radial leading
potential const·R²(R−πα'mk)². The finite fuzzy radius differs
by its true Casimir (k²−1), and the exact classical scalar F/D
potential differs by 1−1/k². No full IIB equation or all-orders
DBI/α' correction is inferred.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.N1StarDielectricDictionary
open N1StarD5Potential N1StarD5Flux N1StarVacuum

def realPhase(α R:ℝ):ℂ:=Complex.I*((R/(2*Real.sqrt 2*Real.pi*α):ℝ):ℂ)
def probeRadius(k:ℝ)(α m:ℝ):ℝ:=Real.pi*α*m*k
def radialLeading(k α m g R:ℝ):ℝ:=
  2*charge5 α/(g*α*k)*R^2*(R-probeRadius k α m)^2
theorem radial_polynomial(k:ℕ){α:ℝ}(A:0<α)(m R:ℝ):
    Fpolynomial k m (realPhase α R)=
      ((-R*(R-probeRadius k α m)/(8*Real.pi^2*α^2):ℝ):ℂ):=by
  have H:Real.sqrt (2:ℝ)≠0:=by positivity
  have S:((Real.sqrt (2:ℝ):ℝ):ℂ)^2=2:=by exact_mod_cast sq_sqrt (by norm_num:(0:ℝ)≤2)
  unfold Fpolynomial chiralMass realPhase probeRadius
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr A.ne',Complex.ofReal_ne_zero.mpr H,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring_nf
  simp [Complex.I_sq,S]
  <;> ring

theorem actual_radial_leading{k:ℕ}(K:0<k){α:ℝ}(A:0<α)(m g R:ℝ):
    leadingD5 k m g (realPhase α R)=radialLeading k α m g R:=by
  rw [leadingD5,radial_polynomial k A,Complex.normSq_ofReal]
  unfold radialLeading charge5
  norm_num [zpow_neg]
  by_cases G:g=0
  · simp [G]
  · field_simp [G,A.ne',Real.pi_ne_zero,show (k:ℝ)≠0 by exact_mod_cast K.ne']
    <;>ring
theorem finite_gauge_radial{k:ℕ}(K:0<k){α:ℝ}(A:0<α)(m g R:ℝ):
    gaugeEnergy k m g (realPhase α R)=(1-1/(k:ℝ)^2)*radialLeading k α m g R:=by
  rw [exact_ratio K,actual_radial_leading K A]
theorem selected_nonzero_min{k:ℝ}(K:0<k){α m g:ℝ}(A:0<α)(M:0 < m)(G:0 < g)
    {R:ℝ}(R0:0<R):
    radialLeading k α m g R=0↔R=probeRadius k α m:=by
  have P:0<2*charge5 α/(g*α*k):=by unfold charge5;positivity
  unfold radialLeading
  rw [mul_eq_zero,or_iff_right (mul_ne_zero P.ne' (pow_ne_zero _ R0.ne')),pow_eq_zero_iff (by norm_num),sub_eq_zero]
theorem quartic_independent{H α:ℝ}(P:0<H)(A:0<α)(R g:ℝ):
    Tendsto (fun k:ℝ↦k*probeEnergy H R α k g) atTop (𝓝 (2*charge5 α*R^4/(g*α))):=
  large_flux P A R g
theorem radius_finite_gap{k:ℕ}(K:0<k)(α m:ℝ):
    (probeRadius k α m)^2-(Real.pi*α*m)^2*((k:ℝ)^2-1)=(Real.pi*α*m)^2:=by
  unfold probeRadius;ring
#print axioms actual_radial_leading
#print axioms finite_gauge_radial
#print axioms selected_nonzero_min
#print axioms quartic_independent
#print axioms radius_finite_gap
end AdS5CFT4.Localization.N1StarDielectricDictionary
