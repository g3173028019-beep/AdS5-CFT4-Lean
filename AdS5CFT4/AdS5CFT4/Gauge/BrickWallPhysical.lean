import AdS5CFT4.Gauge.BrickWallGeometry
import AdS5CFT4.Gauge.BrickWallLimit
/-! Proper-distance brick-wall divergence of the actual optical
volumes, with outer wall fixed. Distinguish the full ten-
dimensional phase measure (k=5) from a fixed finite five-
dimensional low-energy truncation (k=0). These are local WKB
volume coefficients, not a quantum renormalization of BH area. -/
noncomputable section
namespace AdS5CFT4.Gauge.BrickWall
open Real MeasureTheory Set Filter Matrix
open scoped Topology
open AdS5CFT4.Moduli.Black
def opticalVolumeK(k:ℕ)(L H b s:ℝ):ℝ:=∫u in s..b,measureK k L H u
theorem true_optical_volume(k:ℕ){L H b s:ℝ}(hL:0<L)(hH:0<H)(hs:0<s)(hsb:s≤b):
    opticalVolumeK k L H b s=(∫u in s..b,sqrt (det (opticalGram k L H u))):=by
  unfold opticalVolumeK
  apply intervalIntegral.integral_congr_Ioo_of_le hsb
  intro u hu
  exact (actual_optical_density k hL hH (lt_trans hs hu.1)).symm
theorem actual_volume_limit(k:ℕ){L H b:ℝ}(hL:0<L)(hH:0<H)(hb:0<b):
    Tendsto (fun s:ℝ=>properRadius L H s^(3+k)*opticalVolumeK k L H b s)
      (𝓝[>] 0) (𝓝 ((H/L)^3*L^k/((3+k:ℕ):ℝ)/surface L H^(4+k))):=by
  have A:=actual_scaled_integral (3+k) (by omega) (regular_cont k hL hH) hb
  rw [horizon_regular k hL hH] at A
  have B:=(properRadius_tangent hL hH).pow (3+k)
  have C:=B.mul A
  have E:(1:ℝ)^(3+k)*((H/L)^3*L^k/surface L H^(4+k)/((3+k:ℕ):ℝ))=
      (H/L)^3*L^k/((3+k:ℕ):ℝ)/surface L H^(4+k):=by ring
  rw [E] at C
  apply C.congr'
  have Hb:∀ᶠ s in 𝓝[>] (0:ℝ),s<b:=
    (show ∀ᶠ s in 𝓝 (0:ℝ),s<b from Iio_mem_nhds hb).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,Hb] with s (hs:0<s) hsb
  have J:opticalVolumeK k L H b s=(∫u in s..b,wallDensity (3+k) (regularK k L H) u):=by
    unfold opticalVolumeK
    apply intervalIntegral.integral_congr_Ioo_of_le hsb.le
    intro u hu
    rw [actual_measure_factor k hL hH (lt_trans hs hu.1),wallDensity]
    congr 2
    omega
  change (properRadius L H s/s)^(3+k)*(s^(3+k)*(∫u in s..b,wallDensity (3+k) (regularK k L H) u))=
    properRadius L H s^(3+k)*opticalVolumeK k L H b s
  rw [J,div_pow]
  field_simp [hs.ne']
def horizonArea3(L H:ℝ):ℝ:=(H/L)^3
def horizonArea8(L H:ℝ):ℝ:=horizonArea3 L H*AdS5CFT4.Gauge.KKThermal.angularVolume 6*L^5
def opticalVolume5(L H b s:ℝ):ℝ:=opticalVolumeK 0 L H b s
def opticalVolume10(L H b s:ℝ):ℝ:=
    AdS5CFT4.Gauge.KKThermal.angularVolume 6*opticalVolumeK 5 L H b s
theorem physical_optical_limits {L H b:ℝ}(hL:0<L)(hH:0<H)(hb:0<b):
    Tendsto (fun s:ℝ=>properRadius L H s^3*opticalVolume5 L H b s) (𝓝[>] 0)
      (𝓝 (horizonArea3 L H/(3*surface L H^4))) ∧
    Tendsto (fun s:ℝ=>properRadius L H s^8*opticalVolume10 L H b s) (𝓝[>] 0)
      (𝓝 (horizonArea8 L H/(8*surface L H^9))):=by
  constructor
  · have A:=actual_volume_limit 0 hL hH hb
    convert A using 1 <;>simp [opticalVolume5,horizonArea3] <;>ring
  · have A:=(actual_volume_limit 5 hL hH hb).const_mul (AdS5CFT4.Gauge.KKThermal.angularVolume 6)
    convert A using 1
    · funext s;norm_num [opticalVolume10];ring
    · norm_num [horizonArea8,horizonArea3];ring
#print axioms true_optical_volume
#print axioms physical_optical_limits
end AdS5CFT4.Gauge.BrickWall
