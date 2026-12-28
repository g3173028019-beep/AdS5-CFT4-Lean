import AdS5CFT4.Gauge.ModularBlackRank
import AdS5CFT4.Localization.IIBR4Matched
/-! The unit D-instanton harmonic of the selected thermal
higher-derivative correction, from the actual all-row chiral
Fourier projection and real Bessel Schwinger-integral limit.
This is not the full finite-temperature D-instanton collective
coordinate path integral. The period cosine moment is the
complex ±1 coefficient; a cosine series term is twice it. -/
noncomputable section
namespace AdS5CFT4.Gauge.ModularBlack
open Real MeasureTheory Filter UpperHalfPlane
open scoped Topology UpperHalfPlane
open AdS5CFT4.Localization.IIBR4Lattice (point E)
open AdS5CFT4.Localization.IIBR4Fourier (osc unitCharge first)
open AdS5CFT4.Localization.IIBR4Heat (K₁)
def cosineRelative(N:ℕ)(y:ℝ)(hy:0<y):ℝ:=
    ∫x in (0:ℝ)..1,cos (2*π*x)*relativeN N (point x y hy)
def sineRelative(N:ℕ)(y:ℝ)(hy:0<y):ℝ:=
    ∫x in (0:ℝ)..1,sin (2*π*x)*relativeN N (point x y hy)
theorem exact_cosine_relative(N:ℕ){y:ℝ}(hy:0<y):
    cosineRelative N y hy=15/(16*colorRadius N*sqrt (colorRadius N))*unitCharge y hy:=by
  unfold cosineRelative relativeN unitCharge osc
  simp_rw [show ∀x:ℝ,cos (2*π*x)*(15*E (point x y hy)/(16*colorRadius N*sqrt (colorRadius N)))=
    15/(16*colorRadius N*sqrt (colorRadius N))*(cos (2*π*x)*E (point x y hy)) by intro x;ring]
  rw [intervalIntegral.integral_const_mul]
theorem actual_unit_instanton(N:ℕ){y:ℝ}(hy:0<y):
    cosineRelative N y hy=15*π*sqrt y*K₁ (2*π*y)/(2*colorRadius N*sqrt (colorRadius N)) ∧
    sineRelative N y hy=0:=by
  constructor
  · rw [exact_cosine_relative N hy,first hy]
    ring
  · unfold sineRelative relativeN
    simp_rw [show ∀x:ℝ,sin (2*π*x)*(15*E (point x y hy)/(16*colorRadius N*sqrt (colorRadius N)))=
      15/(16*colorRadius N*sqrt (colorRadius N))*(sin (2*π*x)*E (point x y hy)) by intro x;ring]
    rw [intervalIntegral.integral_const_mul,AdS5CFT4.Localization.IIBR4Matched.sin_zero hy,mul_zero]
theorem actual_semiclassical_thermal(N:ℕ):
    Tendsto (fun y:ℝ=>if hy:0<y then exp (2*π*y)*cosineRelative N y hy else 0)
      atTop (𝓝 (15*π/(4*colorRadius N*sqrt (colorRadius N)))):=by
  have T:=AdS5CFT4.Localization.IIBR4Matched.semiclassical.const_mul (15/(16*colorRadius N*sqrt (colorRadius N)))
  have H:15/(16*colorRadius N*sqrt (colorRadius N))*(4*π)=15*π/(4*colorRadius N*sqrt (colorRadius N)):=by ring
  rw [H] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp only [dif_pos hy,exact_cosine_relative N hy]
  ring
#print axioms actual_unit_instanton
#print axioms actual_semiclassical_thermal
end AdS5CFT4.Gauge.ModularBlack
