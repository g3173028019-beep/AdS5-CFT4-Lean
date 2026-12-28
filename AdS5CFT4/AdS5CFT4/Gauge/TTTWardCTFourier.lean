import AdS5CFT4.Gauge.TTTWardCTBlock
import AdS5CFT4.Gauge.TTTWardRenormalized
/-! Actual intrinsic curvature-square mixed three-source contact,
with the same true second spatial jets and exact Fourier
polarization as the original EH vertex. This identifies both
subtractions in the literal cutoff Ward with genuine intrinsic
Einstein and curvature-square density functionals. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic AdS5CFT4.Protected.BoundaryTT
open AdS5CFT4.Gauge.RCurrentJJJ (Vec step actual_phase_jet actual_phase_conservation mixedEight)
open Matrix

def ctPoly(a b a0 a1 b0 b1 f0 f1 f00 f01 f11:ℂ):ℂ:=
    -(f00+f11)*(a*(f00-f11)+(a0+b1)*f0+(b0-a1)*f1+2*b*f01)
theorem real_CT_poly(a b f a0 a1 b0 b1 f0 f1 a00 a01 a11 b00 b01 b11 f00 f01 f11:ℝ)
    (hp:a00/2-a11/2+b01=0):
    (ctCubic (block a b f) (grad a0 a1 b0 b1 f0 f1) (hess a00 a01 a11 b00 b01 b11 f00 f01 f11):ℂ)=
      ctPoly a b a0 a1 b0 b1 f0 f1 f00 f01 f11:=by
  rw [actual_CT_block_cubic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp]
  unfold ctPoly ricciMix
  push_cast
  ring

theorem actual_second_wave_jet(k x:Vec)(μ ν:I):
    HasDerivAt (fun t=>(k μ:ℂ)*Complex.I*wavePhase k (step x ν t))
      (-(k μ:ℂ)*(k ν:ℂ)*wavePhase k x) 0:=by
  apply ((actual_phase_jet k x ν).const_mul ((k μ:ℂ)*Complex.I)).congr_deriv
  calc _=(k μ:ℂ)*(k ν:ℂ)*wavePhase k x*(Complex.I*Complex.I):=by ring
       _=_:=by rw [Complex.I_mul_I];ring

theorem actual_baseCurvature_zero(p q:ℝ)(x:Vec):
    (-(p:ℂ)^2*((-2*(p:ℂ)*q)*wavePhase (rvec p q) x))/2-
      (-(q:ℂ)^2*((-2*(p:ℂ)*q)*wavePhase (rvec p q) x))/2-
      (p:ℂ)*q*(((p:ℂ)^2-(q:ℂ)^2)*wavePhase (rvec p q) x)=0:=by ring

theorem ct_mixed(a b a0 a1 b0 b1 f0 f1 f00 f01 f11 g0 g1 g00 g01 g11:ℂ):
    mixedEight (fun s t u=>ctPoly (s*a) (s*b) (s*a0) (s*a1) (s*b0) (s*b1)
      (t*f0+u*g0) (t*f1+u*g1) (t*f00+u*g00) (t*f01+u*g01) (t*f11+u*g11))=
      -(f00+f11)*(a*(g00-g11)+(a0+b1)*g0+(b0-a1)*g1+2*b*g01)-
      (g00+g11)*(a*(f00-f11)+(a0+b1)*f0+(b0-a1)*f1+2*b*f01):=by
  unfold mixedEight ctPoly
  ring

def phasedCTCubic(p q u v:ℝ)(x:Vec):ℂ:=
    let γ:=wavePhase (rvec p q) x
    let P:=wavePhase (pvec p) x
    let Q:=wavePhase (qvec q) x
    let a:=(-2*(p:ℂ)*q)*γ
    let b:=((p:ℂ)^2-(q:ℂ)^2)*γ
    mixedEight (fun s t w=>ctPoly (s*a) (s*b)
      (s*((-(p:ℂ))*Complex.I*a)) (s*((-(q:ℂ))*Complex.I*a))
      (s*((-(p:ℂ))*Complex.I*b)) (s*((-(q:ℂ))*Complex.I*b))
      (t*((p:ℂ)*Complex.I*u*P)+w*0) (t*0+w*((q:ℂ)*Complex.I*v*Q))
      (t*(-(p:ℂ)^2*u*P)+w*0) (t*0+w*0) (t*0+w*(-(q:ℂ)^2*v*Q)))

theorem actual_phased_CT_cubic(p q u v:ℝ)(x:Vec):
    phasedCTCubic p q u v x=((p*q*(p^4-q^4)*u*v:ℝ):ℂ):=by
  unfold phasedCTCubic
  dsimp only
  rw [ct_mixed]
  have E:=actual_phase_conservation (pvec p) (qvec q) x
  change wavePhase (rvec p q) x*wavePhase (pvec p) x*wavePhase (qvec q) x=1 at E
  push_cast
  calc _=-(Complex.I*Complex.I)*(p*q*(p^4-q^4)*u*v:ℂ)*
       (wavePhase (rvec p q) x*wavePhase (pvec p) x*wavePhase (qvec q) x):=by ring
       _=_:=by rw [Complex.I_mul_I,E];ring

def actualIntrinsicCT(L G μ p q ε:ℝ)(x:Vec):ℂ:=
    (κ L G/(2*ε^2):ℂ)*phasedCubic p q (profile p ε) (profile q ε) x-
    (κ L G*normalizedSubWork (μ*ε):ℂ)*phasedCTCubic p q (profile p ε) (profile q ε) x

theorem actual_intrinsic_contact(L G μ p q ε:ℝ)(x:Vec):
    actualIntrinsicCT L G μ p q ε x=
      (-(p*q*profile p ε*profile q ε*(localCT L G μ p ε-localCT L G μ q ε):ℝ):ℂ):=by
  unfold actualIntrinsicCT localCT
  rw [actual_phased_cubic,actual_phased_CT_cubic]
  push_cast
  ring
theorem actual_complete_cutoff_ward(L G μ p q ε:ℝ)(x:Vec):
    (bareWard L G p q ε:ℂ)+actualIntrinsicCT L G μ p q ε x=(renWard L G μ p q ε:ℂ):=by
  rw [actual_intrinsic_contact]
  unfold renWard
  push_cast
  ring
#print axioms real_CT_poly
#print axioms actual_phased_CT_cubic
#print axioms actual_intrinsic_contact
#print axioms actual_complete_cutoff_ward
end AdS5CFT4.Gauge.TTTWard
