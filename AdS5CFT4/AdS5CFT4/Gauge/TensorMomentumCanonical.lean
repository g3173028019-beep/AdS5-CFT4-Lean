import AdS5CFT4.Gauge.TensorMomentumGeometry
import AdS5CFT4.Gauge.ShearComplexWork
/-! Nonzero momentum Fourier tensor in the actual black D3 metric.
The q=−iω Laplace clock and physical z-momentum k are both scaled by
L²/H. Conversion from v,r to static t and s=H/r is explicit.
The canonical flux is J=f φ_s/s³ and J_s=(q²/f+k²)φ/s³. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
def df (s:ℝ):ℝ:=-4*s^3
def dimEF (q:ℂ) (k s:ℝ) (R D DD:ℂ):ℂ:=
  (black s:ℂ)*DD+((df s:ℂ)-3*(black s:ℂ)/(s:ℂ)-2*q)*D+(3*q/(s:ℂ)-(k:ℂ)^2)*R
/-- Direct substitution of physical radial, EF-time and z coordinate
Fourier jets into the actual anisotropic Einstein row. -/
def physicalFourierRow (L H:ℝ) (q:ℂ) (k s:ℝ) (R D DD:ℂ):ℂ:=
  let r:ℝ:=H/s
  let F:ℝ:=AdS5CFT4.Moduli.Black.lapse L H r
  let Fd:ℝ:=AdS5CFT4.Moduli.Black.lapseD L H r
  let r1:ℂ:=-(s:ℂ)^2/(H:ℂ)*D
  let r2:ℂ:=(s:ℂ)^4/(H:ℂ)^2*DD+2*(s:ℂ)^3/(H:ℂ)^2*D
  let qP:ℂ:=q*(H:ℂ)/(L:ℂ)^2
  let kP:ℂ:=(k:ℂ)*(H:ℂ)/(L:ℂ)^2
  2*qP*r1+(F:ℂ)*r2+((Fd:ℂ)+3/(r:ℂ)*(F:ℂ))*r1+
    3/(r:ℂ)*qP*R-(L:ℂ)^2/(r:ℂ)^2*kP^2*R
theorem physical_fourier_dimensionless {L H s:ℝ} (hL:0<L) (hH:0<H) (hs:0<s) (q:ℂ) (k:ℝ) (R D DD:ℂ):
    physicalFourierRow L H q k s R D DD=(s:ℂ)^2/(L:ℂ)^2*dimEF q k s R D DD:=by
  unfold physicalFourierRow dimEF df black
    AdS5CFT4.Moduli.Black.lapse AdS5CFT4.Moduli.Black.lapseD
  push_cast
  field_simp [ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr hs.ne'] <;>ring
def dimStatic (q:ℂ) (k s:ℝ) (R D DD:ℂ):ℂ:=
  (black s:ℂ)*DD+((df s:ℂ)-3*(black s:ℂ)/(s:ℂ))*D-(q^2/(black s:ℂ)+(k:ℂ)^2)*R
def clock (q:ℂ) (s:ℝ):ℂ:=Complex.exp (q*(T s:ℂ))
theorem clock_d (q:ℂ) {s:ℝ} (hs:s∈exterior):
    HasDerivAt (clock q) (q/(black s:ℂ)*clock q s) s:=by
  have D:=((dT ⟨by linarith [hs.1],hs.2⟩).ofReal_comp.const_mul q).cexp
  apply D.congr_deriv
  unfold clock;push_cast;ring
theorem EF_static_clock {q:ℂ} {s:ℝ} (hs:s∈exterior) (k:ℝ) (R D DD:ℂ):
    dimEF q k s (clock q s*R) (clock q s*(D+q/(black s:ℂ)*R))
      (clock q s*(DD+2*q/(black s:ℂ)*D+
          (q^2/(black s:ℂ)^2-q*(df s:ℂ)/(black s:ℂ)^2)*R))=
      clock q s*dimStatic q k s R D DD:=by
  unfold dimEF dimStatic
  have f:=bpos ⟨hs.1.le,hs.2⟩
  field_simp [ofReal_ne_zero.mpr hs.1.ne',ofReal_ne_zero.mpr f.ne'] <;>ring
def canonicalRow (q:ℂ) (k s:ℝ) (W:UP):UP:=
  ((s:ℂ)^3/(black s:ℂ)*W.2,(q^2/(black s:ℂ)+(k:ℂ)^2)/(s:ℂ)^3*W.1)
theorem canonical_from_static {q:ℂ} {k s:ℝ} (hs:s∈exterior) {R D DD:ℂ}
    (eq:dimStatic q k s R D DD=0):
    canonicalRow q k s (R,(black s:ℂ)/(s:ℂ)^3*D)=
      (D,((df s:ℂ)/(s:ℂ)^3-3*(black s:ℂ)/(s:ℂ)^4)*D+(black s:ℂ)/(s:ℂ)^3*DD):=by
  have f:=bpos ⟨hs.1.le,hs.2⟩
  have h:((s:ℂ))≠0:=ofReal_ne_zero.mpr hs.1.ne'
  unfold canonicalRow dimStatic at *
  ext1 <;>simp only [Prod.fst,Prod.snd]
  · field_simp [h,ofReal_ne_zero.mpr f.ne']
  · field_simp [h,ofReal_ne_zero.mpr f.ne'] at *
    linear_combination -eq
#print axioms physical_fourier_dimensionless
#print axioms EF_static_clock
#print axioms canonical_from_static
end AdS5CFT4.Gauge.TensorMomentum

