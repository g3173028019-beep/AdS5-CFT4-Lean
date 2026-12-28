import AdS5CFT4.Protected.TauKKGravitonAngular
import AdS5CFT4.Gauge.TTTRadialVertex
import AdS5CFT4.Protected.TauKKQuarticCanonical
/-! Canonical complex coefficient of the massive real TT harmonic
pair. The radial kinetic coefficient follows from the actual EH
radial shear quadratic, integrated against the measured real
sphere mode. The TT tensor polarization has Tr(H²)=1. Lorentzian
covariance of the prescribed 5d Fierz-Pauli mode supplies the
corresponding canonical kinetic normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
open Complex Real MeasureTheory Finset Matrix
open AdS5CFT4.Gauge.GravitonCubic
open AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open AdS5CFT4.Protected.KK.ThreeForm.TauQuartic (canonScale norm_pos canon_scale_sq)
open scoped Classical ComplexConjugate

lemma actual_wave_square(n:ℕ)(a:ℂ):
 (∫s:RoundFive.S,(realWave (n+1) a s)^2 ∂RoundFive.angular)=2*externalAngularNorm (n+1)*normSq a:=by
 have H(s:RoundFive.S):(realWave (n+1) a s)^2=
  2*(realWave (n+1) a s*(conj a*selectedGlobal (n+1) s).re):=by
  unfold realWave
  simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
 simp_rw [H]
 rw [integral_const_mul,actual_real_wave_angle,mul_comm a,←normSq_eq_conj_mul_self,Complex.ofReal_re]
 ring

def spinRadial(P:ℝ)(n:ℕ)(a:ℂ)(H:M):ℝ:=
 P*(∫s:RoundFive.S,radialFactor H (realWave (n+1) a s • H) 0 ∂RoundFive.angular)

theorem actual_spin_radial(P:ℝ)(n:ℕ)(a:ℂ)(H:M)(h0:H.trace=0)(h1:(H*H).trace=1):
 spinRadial P n a H= -(P*externalAngularNorm (n+1)/2)*normSq a:=by
 have J(s:RoundFive.S):radialFactor H (realWave (n+1) a s • H) 0=
  -(realWave (n+1) a s)^2/4:=by
  rw [radial_quadratic H _ (by rw [trace_smul,h0,smul_zero]),Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,h1]
  simp [smul_eq_mul]
  ring
 unfold spinRadial
 simp_rw [J]
 rw [integral_div,integral_neg,actual_wave_square]
 ring

def spinScale(P:ℝ)(q:ℕ):ℝ:=(sqrt (P*externalAngularNorm q/2))⁻¹
lemma spin_scale_sq{P:ℝ}(hP:0<P)(q:ℕ):
 spinScale P q^2=(P*externalAngularNorm q/2)⁻¹:=by
 have H:=norm_pos q
 unfold spinScale
 rw [inv_pow,sq_sqrt (by positivity : 0≤P*externalAngularNorm q/2)]
lemma spin_scale_pos{P:ℝ}(hP:0<P)(q:ℕ):0<spinScale P q:=by
 have H:=norm_pos q
 unfold spinScale
 exact inv_pos.mpr (sqrt_pos.mpr (by positivity))

theorem canonical_radial{P:ℝ}(hP:0<P)(n:ℕ)(a:ℂ)(H:M)(h0:H.trace=0)(h1:(H*H).trace=1):
 spinRadial P n ((spinScale P (n+1):ℂ)*a) H= -normSq a:=by
 rw [actual_spin_radial _ _ _ _ h0 h1,normSq_mul,normSq_ofReal,←pow_two,spin_scale_sq hP]
 field_simp [hP.ne',(norm_pos (n+1)).ne']

#print axioms actual_spin_radial
#print axioms canonical_radial
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
