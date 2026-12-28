import AdS5CFT4.Gauge.StripTomographyWidth
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Static Lorentzian metric L²/z²(-F dt²+H² dz²+dx²+dy²+dw²).
Use monotone radial coordinate on one half of the connected tilted
strip, t=t(z),x=x(z). Energy E has the sign opposite to canonical
time momentum. The boundary HJ theorem requires a regular
parameterized extremal family at fixed UV cutoff. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real Matrix

def tiltGram(L z H F X T:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![L^2/z^2*(H^2+X^2-F*T^2),0,0;0,L^2/z^2,0;0,0,L^2/z^2]
def tiltSpeed(H F X T:ℝ):ℝ:=sqrt (H^2+X^2-F*T^2)
def tiltArea(L z H F X T:ℝ):ℝ:=L^3/z^3*tiltSpeed H F X T
def tiltP(z H F X T:ℝ):ℝ:=X/(z^3*tiltSpeed H F X T)
def tiltE(z H F X T:ℝ):ℝ:=F*T/(z^3*tiltSpeed H F X T)
def tiltD(z F P E:ℝ):ℝ:=1-z^6*(P^2-E^2/F)
def radialX(z H F P E:ℝ):ℝ:=H*z^3*P/sqrt (tiltD z F P E)
def radialT(z H F P E:ℝ):ℝ:=H*z^3*E/(F*sqrt (tiltD z F P E))

theorem tilt_actual_measure {L z H F X T:ℝ}(lp:0<L)(zp:0<z)
    (sp:0<H^2+X^2-F*T^2):
    sqrt ((tiltGram L z H F X T).det)=tiltArea L z H F X T:=by
  rw [tiltGram,det_fin_three]
  norm_num
  rw [show L^2/z^2*(H^2+X^2-F*T^2)*(L^2/z^2)*(L^2/z^2)=
    (L^3/z^3)^2*(H^2+X^2-F*T^2) by field_simp [zp.ne'] <;> ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rfl

theorem tilt_denom_actual {z H F X T:ℝ}(zp:0<z)(hp:0<H)(fp:0<F)
    (sp:0<H^2+X^2-F*T^2):
    tiltD z F (tiltP z H F X T) (tiltE z H F X T)=
      (H/tiltSpeed H F X T)^2:=by
  have S:0<tiltSpeed H F X T:=sqrt_pos.mpr sp
  have ss:(tiltSpeed H F X T)^2=H^2+X^2-F*T^2:=sq_sqrt sp.le
  unfold tiltD tiltP tiltE
  field_simp [zp.ne',fp.ne',S.ne']
  linear_combination ss

theorem tilt_actual_first_integral {z H F X T:ℝ}(zp:0<z)(hp:0<H)(fp:0<F)
    (sp:0<H^2+X^2-F*T^2):
    0<tiltD z F (tiltP z H F X T) (tiltE z H F X T) ∧
    radialX z H F (tiltP z H F X T) (tiltE z H F X T)=X ∧
    radialT z H F (tiltP z H F X T) (tiltE z H F X T)=T:=by
  have S:0<tiltSpeed H F X T:=sqrt_pos.mpr sp
  have D:=tilt_denom_actual zp hp fp sp
  refine ⟨by rw [D];positivity,?_,?_⟩
  · unfold radialX
    rw [D,sqrt_sq (div_nonneg hp.le S.le)]
    unfold tiltP
    field_simp [zp.ne',hp.ne',S.ne']
  · unfold radialT
    rw [D,sqrt_sq (div_nonneg hp.le S.le)]
    unfold tiltE
    field_simp [zp.ne',hp.ne',fp.ne',S.ne']

theorem tilt_constructed_branch {z H F P E:ℝ}(zp:0<z)(hp:0<H)(fp:0<F)
    (dp:0<tiltD z F P E):
    H^2+(radialX z H F P E)^2-F*(radialT z H F P E)^2=
      (H/sqrt (tiltD z F P E))^2:=by
  have S:0<sqrt (tiltD z F P E):=sqrt_pos.mpr dp
  have ss:=sq_sqrt dp.le
  unfold radialX radialT
  field_simp [fp.ne',S.ne']
  rw [ss]
  unfold tiltD
  field_simp [fp.ne'] <;> ring

theorem tilt_constructed_momenta {z H F P E:ℝ}(zp:0<z)(hp:0<H)(fp:0<F)
    (dp:0<tiltD z F P E):
    0<H^2+(radialX z H F P E)^2-F*(radialT z H F P E)^2 ∧
    tiltP z H F (radialX z H F P E) (radialT z H F P E)=P ∧
    tiltE z H F (radialX z H F P E) (radialT z H F P E)=E:=by
  have S:0<sqrt (tiltD z F P E):=sqrt_pos.mpr dp
  have D:=tilt_constructed_branch zp hp fp dp
  have speed:tiltSpeed H F (radialX z H F P E) (radialT z H F P E)=
      H/sqrt (tiltD z F P E):=by
    unfold tiltSpeed
    rw [D,sqrt_sq (div_nonneg hp.le S.le)]
  refine ⟨by rw [D];positivity,?_,?_⟩
  · unfold tiltP
    rw [speed]
    unfold radialX
    field_simp [zp.ne',hp.ne',S.ne']
  · unfold tiltE
    rw [speed]
    unfold radialT
    field_simp [zp.ne',hp.ne',fp.ne',S.ne']
 
theorem tilt_actual_canonical {L z H F X T V W:ℝ}
    (sp:0<H^2+X^2-F*T^2):
    HasDerivAt (fun e:ℝ=>tiltArea L z H F (X+e*V) (T+e*W))
      (L^3*(tiltP z H F X T*V-tiltE z H F X T*W)) 0:=by
  have D:HasDerivAt (fun e:ℝ=>H^2+(X+e*V)^2-F*(T+e*W)^2)
      (2*X*V-2*F*T*W) 0:=by
    convert (((((hasDerivAt_id' (0:ℝ)).mul_const V).const_add X).fun_pow 2).const_add (H^2)).sub
      (((((hasDerivAt_id' (0:ℝ)).mul_const W).const_add T).fun_pow 2).const_mul F) using 1 <;> ring
  have S:=D.sqrt (by simpa using sp.ne')
  have R:=S.const_mul (L^3/z^3)
  convert R using 1
  · rfl
  · unfold tiltP tiltE tiltSpeed
    simp only [zero_mul,add_zero]
    by_cases Z:z=0
    · simp [Z]
    · field_simp [Z,(sqrt_pos.mpr sp).ne'] <;> ring

#print axioms tilt_actual_measure
#print axioms tilt_actual_first_integral
#print axioms tilt_constructed_momenta
#print axioms tilt_actual_canonical
end AdS5CFT4.Gauge.StripTomography
