import AdS5CFT4.Protected.GlobalExcitedAmbientRaise
import AdS5CFT4.Protected.GlobalExcitedProfiles
/-! Bind the actual ambient global-isometry raising action on the
normalized ground mode to the independently measured unit KG
vector/radial modes. The phase e^{-i(Δ+j)t} is fixed by the null
ambient raising weight; these real amplitudes are its t=0 read.
This is an original scalar isometry computation, not a guessed
conformal descendant coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Finset MeasureTheory
open AdS5CFT4.Moduli.Global (S3)
open scoped Classical

def ambientPoint(x:ℝ)(s:S3):Ambient:=
 ((1-x)^(-1/2:ℝ),(1-x)^(-1/2:ℝ),fun i=>x^(1/2:ℝ)*(1-x)^(-1/2:ℝ)*coords s i)

lemma point_plus_pos{x:ℝ}(h1:x<1)(s:S3):0<plus (ambientPoint x s):=by
 unfold plus ambientPoint;positivity [sub_pos.mpr h1]

lemma actual_point_hyper{x:ℝ}(h0:0≤x)(h1:x<1)(s:S3):hyper (ambientPoint x s)=1:=by
 unfold hyper ambientPoint plus minus transverse
 have E:∑i:Fin 4,(x^(1/2:ℝ)*(1-x)^(-1/2:ℝ)*coords s i)^2=
  x*((1-x)⁻¹):=by
    have A:(x^(1/2:ℝ))^2=x:=by rw [←sqrt_eq_rpow,sq_sqrt h0]
    have B:((1-x)^(-1/2:ℝ))^2=(1-x)⁻¹:=by
      rw [←rpow_natCast ((1-x)^(-1/2:ℝ)) 2,←rpow_mul (sub_nonneg.mpr h1.le)]
      norm_num [rpow_neg_one]
    simp_rw [mul_pow,A,B,←mul_sum,sphere_coords,mul_one]
 rw [E,←pow_two,←rpow_natCast ((1-x)^(-1/2:ℝ)) 2,←rpow_mul (sub_nonneg.mpr h1.le)]
 norm_num [rpow_neg_one]
 field_simp [show 1-x≠0 by linarith] <;> ring

theorem first_ambient_amplitude(Δ:ℝ){x:ℝ}(h0:0<x)(h1:x<1)(s:S3)(i:Fin 4):
 raiseDir (groundAmbient Δ) i (ambientPoint x s)=
 2*Δ*x^(1/2:ℝ)*(1-x)^(Δ/2)*coords s i:=by
 rw [actual_raise_first Δ _ (point_plus_pos h1 s)]
 unfold ambientPoint plus transverse
 have A:0<1-x:=by linarith
 rw [←rpow_mul A.le]
 have E:(-1/2:ℝ)*(-Δ-1)=Δ/2+1/2:=by ring
 rw [E,rpow_add A]
 have C:(1-x)^(-1/2:ℝ)*(1-x)^(1/2:ℝ)=1:=by rw [←rpow_add A];norm_num
 calc _=2*Δ*x^(1/2:ℝ)*(1-x)^(Δ/2)*coords s i*((1-x)^(-1/2:ℝ)*(1-x)^(1/2:ℝ)):=by ring
      _=_:=by rw [C,mul_one]

theorem second_ambient_amplitude(Δ:ℝ){x:ℝ}(h0:0<x)(h1:x<1)(s:S3):
 (∑a:Fin 4,raiseDir (raiseDir (groundAmbient Δ) a) a (ambientPoint x s))=
 -4*Δ*(2-(Δ+1)*x)*(1-x)^(Δ/2):=by
 rw [actual_raise_trace Δ _ (point_plus_pos h1 s)]
 unfold ambientPoint plus minus transverse
 have P:0<1-x:=by linarith
 have E:∑i:Fin 4,(x^(1/2:ℝ)*(1-x)^(-1/2:ℝ)*coords s i)^2=x*(1-x)⁻¹:=by
  have A:(x^(1/2:ℝ))^2=x:=by rw [←sqrt_eq_rpow,sq_sqrt h0.le]
  have B:((1-x)^(-1/2:ℝ))^2=(1-x)⁻¹:=by
    rw [←rpow_natCast ((1-x)^(-1/2:ℝ)) 2,←rpow_mul P.le]
    norm_num [rpow_neg_one]
  simp_rw [mul_pow,A,B,←mul_sum,sphere_coords,mul_one]
 rw [E,←rpow_mul P.le,←rpow_mul P.le]
 have J:(1-x)^(-1/2:ℝ)*(1-x)^((-1/2)*(-Δ-1))=(1-x)^(Δ/2):=by rw [←rpow_add P];congr 1;ring
 have K:(1-x)⁻¹*(1-x)^((-1/2)*(-Δ-2))=(1-x)^(Δ/2):=by
  rw [←rpow_neg_one,←rpow_add P];congr 1;ring
 calc _= -8*Δ*((1-x)^(-1/2:ℝ)*(1-x)^((-1/2)*(-Δ-1)))+
    4*Δ*(Δ+1)*x*((1-x)⁻¹*(1-x)^((-1/2)*(-Δ-2))):=by ring
      _=_:=by rw [J,K];ring

theorem normalized_first_raise{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(h0:0<x)(h1:x<1)(s:S3)(i:Fin 4):
 sqrt (normFactor L Δ)*raiseDir (groundAmbient Δ) i (ambientPoint x s)=
 sqrt (2*Δ)*vV L Δ x s i:=by
 rw [first_ambient_amplitude Δ h0 h1,vV,angular_one_mode,vectorHarmonic]
 have H:0<Δ:=by linarith
 have K:0<Δ-1:=by linarith
 have C:2*Δ*sqrt (normFactor L Δ)=sqrt (2*Δ)*sqrt (vectorFactor L Δ)*2/sqrt (2*π^2):=by
  rw [actual_norm_factor hL hΔ,vectorFactor_read hL hΔ]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,div_pow,sq_sqrt (by positivity : 0≤(Δ-1)/(2*π^2*L^3)),
    sq_sqrt (by positivity : 0≤2*Δ),sq_sqrt (by positivity : 0≤Δ*(Δ-1)/(2*L^3)),
    sq_sqrt (by positivity : 0≤2*π^2)]
  field_simp [hL.ne',pi_ne_zero] <;> ring
 calc _=(2*Δ*sqrt (normFactor L Δ))*x^(1/2:ℝ)*(1-x)^(Δ/2)*coords s i:=by ring
      _=_:=by rw [C];ring

theorem normalized_second_raise{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(h0:0<x)(h1:x<1)(s:S3):
 sqrt (normFactor L Δ)*(∑a:Fin 4,raiseDir (raiseDir (groundAmbient Δ) a) a (ambientPoint x s))=
 -4*sqrt (2*Δ*(Δ-1))*vR L Δ x:=by
 rw [second_ambient_amplitude Δ h0 h1,radial_mode_ratio hL hΔ]
 unfold v0 normalizedMode
 rw [literal_ground_power hΔ]
 have H:0<Δ:=by linarith
 have K:0<Δ-1:=by linarith
 have C:sqrt (2*Δ*(Δ-1))*sqrt (2*Δ/(Δ-1))=2*Δ:=by
  rw [←sqrt_mul (by positivity)]
  have E:2*Δ*(Δ-1)*(2*Δ/(Δ-1))=(2*Δ)^2:=by field_simp [K.ne'] <;> ring
  rw [E,sqrt_sq (by linarith)]
 calc _= -4*(2*Δ)*(1-(Δ+1)*x/2)*(sqrt (normFactor L Δ)*(1-x)^(Δ/2)):=by ring
      _= -4*(sqrt (2*Δ*(Δ-1))*sqrt (2*Δ/(Δ-1)))*(1-(Δ+1)*x/2)*(sqrt (normFactor L Δ)*(1-x)^(Δ/2)):=by rw [C]
      _=_:=by ring

#print axioms actual_point_hyper
#print axioms normalized_first_raise
#print axioms normalized_second_raise
end AdS5CFT4.Protected.GlobalQuartic.Excited
