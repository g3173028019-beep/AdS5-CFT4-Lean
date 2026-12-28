import AdS5CFT4.Perturbative.TorusC111CoeffDerivative
/-! Hyperbolically normalized derivatives and their genuine scalar
product in the τ upper-half-plane. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real Complex
open scoped UpperHalfPlane

def labelCoeff(k:Labels)(x y:ℝ):ℝ:=coeffXY (k 0) (k 1) x y
def labelCoeffX(k:Labels)(x y:ℝ):ℝ:=coeffX (k 0) (k 1) x y
def labelCoeffY(k:Labels)(x y:ℝ):ℝ:=coeffY (k 0) (k 1) x y

theorem raw_re(z:ℍ)(k:Labels):(rawMomentum z k).re=(k 0:ℝ)*z.re+k 1:=by
  unfold rawMomentum
  simp [Complex.mul_re]

theorem raw_im(z:ℍ)(k:Labels):(rawMomentum z k).im=(k 0:ℝ)*z.im:=by
  unfold rawMomentum
  simp [Complex.mul_im]

theorem realD_raw(z:ℍ)(k:Labels):realD (k 0) (k 1) z.re z.im=momentumNorm2 (rawMomentum z k):=by
  rw [momentumNorm2,raw_re,raw_im,realD]

theorem realD_ne(z:ℍ)(k:Labels)(hk:k≠0):realD (k 0) (k 1) z.re z.im≠0:=by
  rw [realD_raw]
  exact (momentumNorm2_pos _ (raw_nonzero z k hk)).ne'

theorem label_coeff_eq(z:ℍ)(k:Labels):labelCoeff k z.re z.im=realGreenCoeff z k:=by
  unfold labelCoeff coeffXY realGreenCoeff
  rw [realD_raw,momentumNorm2_eq]
  rfl

theorem normalized_coeff_x(z:ℍ)(k:Labels)(h:k≠0):
    z.im*labelCoeffX k z.re z.im =
      (-2*(rawMomentum z k).re*(rawMomentum z k).im)*labelCoeff k z.re z.im/
      momentumNorm2 (rawMomentum z k):=by
  simp only [labelCoeffX,labelCoeff,coeffX,coeffXY,←realD_raw,raw_re,raw_im]
  ring

theorem normalized_coeff_y(z:ℍ)(k:Labels)(h:k≠0):
    z.im*labelCoeffY k z.re z.im =
      ((rawMomentum z k).re^2-(rawMomentum z k).im^2)*labelCoeff k z.re z.im/
      momentumNorm2 (rawMomentum z k):=by
  simp only [labelCoeffY,labelCoeff,coeffY,coeffXY,←realD_raw,raw_re,raw_im]
  field_simp [realD_ne z k h,Real.pi_ne_zero]
  unfold realD
  ring

def lapsePair(z:ℍ)(p q r:Labels):ℝ:=
  z.im^2*(labelCoeffX p z.re z.im*labelCoeffX q z.re z.im+
    labelCoeffY p z.re z.im*labelCoeffY q z.re z.im)*labelCoeff r z.re z.im

theorem lapsePair_eq(z:ℍ)(p q r:Labels)(hp:p≠0)(hq:q≠0)(hr:r≠0):
    lapsePair z p q r=(z.im/Real.pi)^3*gradientDot (rawMomentum z p) (rawMomentum z q)/
      (momentumNorm2 (rawMomentum z p)^2*momentumNorm2 (rawMomentum z q)^2*
        momentumNorm2 (rawMomentum z r)):=by
  unfold lapsePair
  rw [show z.im^2*(labelCoeffX p z.re z.im*labelCoeffX q z.re z.im+
    labelCoeffY p z.re z.im*labelCoeffY q z.re z.im)=
      (z.im*labelCoeffX p z.re z.im)*(z.im*labelCoeffX q z.re z.im)+
      (z.im*labelCoeffY p z.re z.im)*(z.im*labelCoeffY q z.re z.im) by ring]
  rw [normalized_coeff_x z p hp,normalized_coeff_x z q hq,
    normalized_coeff_y z p hp,normalized_coeff_y z q hq]
  have P:momentumNorm2 (rawMomentum z p)≠0:=(momentumNorm2_pos _ (raw_nonzero z p hp)).ne'
  have Q:momentumNorm2 (rawMomentum z q)≠0:=(momentumNorm2_pos _ (raw_nonzero z q hq)).ne'
  have R:momentumNorm2 (rawMomentum z r)≠0:=(momentumNorm2_pos _ (raw_nonzero z r hr)).ne'
  simp only [labelCoeff,coeffXY,realD_raw,gradientDot]
  field_simp [P,Q,R,Real.pi_ne_zero]
  ring

#print axioms normalized_coeff_x
#print axioms normalized_coeff_y
#print axioms lapsePair_eq
end AdS5CFT4.Perturbative.Torus
