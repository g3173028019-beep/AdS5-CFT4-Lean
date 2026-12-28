import AdS5CFT4.Gauge.BrickWallPhysical
import AdS5CFT4.Gauge.BrickWallGas
import AdS5CFT4.Gauge.KKThermalParity
/-! Local optical WKB thermal entropy (not covariant BH entropy).
Use ordinary massless energy density and isotropic kinetic pressure
e/d; the latter and zero chemical potential s=(e+P)/T are the
thermodynamic input. The divergent proper cutoff powers and
coefficients follow from the actual independent integrals. -/
noncomputable section
namespace AdS5CFT4.Gauge.BrickWall
open Real MeasureTheory Set Filter AdS5CFT4.Moduli.KKWeyl
open scoped Topology
open AdS5CFT4.Gauge.KKThermal (angularVolume bosonChar fermionChar actual_split_chars)
open AdS5CFT4.Moduli.Black (properRadius)
theorem finite_truncation_physical_count:
    bosonChar 2 1=128 ∧ fermionChar 2 1=128:=by
  have A:=actual_split_chars 2 1
  rw [(primary_two (-1)).1,(primary_two 1).1] at A
  norm_num at A
  constructor <;>linarith [A.1,A.2]
def energyDensity(d:ℕ)(β:ℝ):ℝ:=128*angularVolume d/(2*π)^d*
  ((∫p in Ioi (0:ℝ),bose d β p)+(∫p in Ioi (0:ℝ),fermi d β p))
def entropyDensity(d:ℕ)(β:ℝ):ℝ:=(1+1/(d:ℝ))*β*energyDensity d β
def entropyCoefficient(d:ℕ):ℝ:=(1+1/(d:ℝ))*128*angularVolume d/(2*π)^d*
    (2-1/(2:ℝ)^d)*(d.factorial:ℝ)*zetaMoment d
theorem actual_entropy_density(d:ℕ)(hd:0<d){β:ℝ}(hβ:0<β):
    entropyDensity d β=entropyCoefficient d/β^d:=by
  rw [entropyDensity,energyDensity,bose_integral d hd hβ,fermi_integral d hd hβ,entropyCoefficient,pow_succ]
  field_simp [hβ.ne',ne_of_gt (show 0<(d:ℝ) by positivity),Real.pi_ne_zero]
  ring
def physicalBeta(L H:ℝ):ℝ:=2*π/surface L H
theorem hawking_beta {L H:ℝ}(hL:0<L)(hH:0<H):physicalBeta L H=π*L^2/H:=by
  unfold physicalBeta surface;field_simp [hH.ne',hL.ne']
def entropy5(L H b s:ℝ):ℝ:=opticalVolume5 L H b s*entropyDensity 4 (physicalBeta L H)
def entropy10(L H b s:ℝ):ℝ:=opticalVolume10 L H b s*entropyDensity 9 (physicalBeta L H)
theorem actual_atmosphere_proper_limits {L H b:ℝ}(hL:0<L)(hH:0<H)(hb:0<b):
    Tendsto (fun s:ℝ=>properRadius L H s^3*entropy5 L H b s) (𝓝[>] 0)
      (𝓝 ((155/8)*zetaMoment 4/π^6*horizonArea3 L H)) ∧
    Tendsto (fun s:ℝ=>properRadius L H s^8*entropy10 L H b s) (𝓝[>] 0)
      (𝓝 ((15345/1024)*zetaMoment 9/π^14*horizonArea8 L H)):=by
  have p:0<surface L H:=by unfold surface;positivity
  have B:0<physicalBeta L H:=div_pos (by positivity) p
  have A:=physical_optical_limits hL hH hb
  constructor
  · have E:=A.1.mul_const (entropyDensity 4 (physicalBeta L H))
    have C:horizonArea3 L H/(3*surface L H^4)*entropyDensity 4 (physicalBeta L H)=
        (155/8)*zetaMoment 4/π^6*horizonArea3 L H:=by
      rw [actual_entropy_density 4 (by norm_num) B,entropyCoefficient,AdS5CFT4.Gauge.KKThermal.s3_volume,physicalBeta]
      norm_num
      field_simp [p.ne',Real.pi_ne_zero]
      ring
    rw [C] at E
    convert E using 1
    funext s;unfold entropy5;ring
  · have E:=A.2.mul_const (entropyDensity 9 (physicalBeta L H))
    have C:horizonArea8 L H/(8*surface L H^9)*entropyDensity 9 (physicalBeta L H)=
        (15345/1024)*zetaMoment 9/π^14*horizonArea8 L H:=by
      rw [actual_entropy_density 9 (by norm_num) B,entropyCoefficient,AdS5CFT4.Gauge.KKThermal.s8_volume,physicalBeta]
      norm_num
      field_simp [p.ne',Real.pi_ne_zero]
      ring
    rw [C] at E
    convert E using 1
    funext s;unfold entropy10;ring
#print axioms finite_truncation_physical_count
#print axioms actual_entropy_density
#print axioms actual_atmosphere_proper_limits
end AdS5CFT4.Gauge.BrickWall
