import AdS5CFT4.Gauge.TTTWardBlock
import AdS5CFT4.Gauge.RCurrentJJJKinematics
/-! Selected nonzero longitudinal graviton Ward: take two
orthogonal momentum axes in a plane and the same transverse
tracefree tensor on the remaining plane. A divergence-free
boundary displacement ξ with momentum r=−p−q is independent of
radius. Complex Fourier amplitudes are the multilinear extension
of the explicitly checked real cubic polynomial. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic
open AdS5CFT4.Gauge.RCurrentJJJ (Vec dot incoming step actual_phase_jet actual_phase_conservation mixedEight)
open Matrix
open scoped BigOperators

abbrev wavePhase:=AdS5CFT4.Gauge.RCurrentJJJ.phase

def pvec(p:ℝ):Vec:=![p,0,0,0]
def qvec(q:ℝ):Vec:=![0,q,0,0]
def disp(p q:ℝ):Vec:=![q,-p,0,0]
def rvec(p q:ℝ):Vec:=incoming (pvec p) (qvec q)
def pureAmp(p q:ℝ)(i j:I):ℝ:=rvec p q i*disp p q j+disp p q i*rvec p q j
def pureField(p q:ℝ)(x:Vec)(i:I):ℂ:= -Complex.I*(disp p q i:ℂ)*wavePhase (rvec p q) x

theorem actual_pure_field_jet(p q:ℝ)(x:Vec)(i j:I):
    HasDerivAt (fun t=>pureField p q (step x i t) j)
      (((rvec p q i*disp p q j:ℝ):ℂ)*wavePhase (rvec p q) x) 0:=by
  unfold pureField
  apply ((actual_phase_jet (rvec p q) x i).const_mul (-Complex.I*(disp p q j:ℂ))).congr_deriv
  push_cast
  calc _=((rvec p q i:ℂ)*(disp p q j:ℂ)*wavePhase (rvec p q) x)*(-(Complex.I*Complex.I)):=by ring
       _=_:=by rw [Complex.I_mul_I];ring

theorem actual_pure_metric(p q:ℝ)(x:Vec)(i j:I):
    deriv (fun t=>pureField p q (step x i t) j) 0+
      deriv (fun t=>pureField p q (step x j t) i) 0=
      (pureAmp p q i j:ℂ)*wavePhase (rvec p q) x:=by
  rw [(actual_pure_field_jet p q x i j).deriv,(actual_pure_field_jet p q x j i).deriv]
  unfold pureAmp
  push_cast
  ring

theorem actual_pure_block(p q:ℝ):
    (fun i j=>pureAmp p q i j)=block (-2*p*q) (p^2-q^2) 0:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pureAmp,rvec,incoming,pvec,qvec,disp,block] <;>ring

theorem divergence_free(p q:ℝ):dot (rvec p q) (disp p q)=0:=by
  simp [dot,rvec,incoming,pvec,qvec,disp,Fin.sum_univ_four]
  ring

def fibre(p x:Vec)(u:ℝ)(i j:I):ℂ:=((block 0 0 u i j:ℝ):ℂ)*wavePhase p x
theorem fibre_phase_jet(p x:Vec)(u:ℝ)(i j μ:I):
    HasDerivAt (fun t=>fibre p (step x μ t) u i j)
      ((p μ:ℂ)*Complex.I*fibre p x u i j) 0:=by
  unfold fibre
  apply ((actual_phase_jet p x μ).const_mul ((block 0 0 u i j:ℝ):ℂ)).congr_deriv
  ring

theorem gauge_phase_jet(p q:ℝ)(x:Vec)(i j μ:I):
    HasDerivAt (fun t=>(pureAmp p q i j:ℂ)*wavePhase (rvec p q) (step x μ t))
      ((rvec p q μ:ℂ)*Complex.I*(pureAmp p q i j:ℂ)*wavePhase (rvec p q) x) 0:=by
  apply ((actual_phase_jet (rvec p q) x μ).const_mul (pureAmp p q i j:ℂ)).congr_deriv
  ring

def blockPolynomial(a b f a0 a1 b0 b1 f0 f1:ℂ):ℂ:=
    a*(f0^2-f1^2)/2+b*f0*f1+f*((a0+b1)*f0+(b0-a1)*f1)
theorem actual_real_polynomial(a b f a0 a1 b0 b1 f0 f1 fr:ℝ):
    (cubicVertex (block a b f) (block 0 0 fr) (grad a0 a1 b0 b1 f0 f1):ℂ)=
      blockPolynomial a b f a0 a1 b0 b1 f0 f1:=by
  rw [actual_full_cubic]
  unfold blockPolynomial
  push_cast
  ring

theorem block_mixed(a b a0 a1 b0 b1 f g f0 f1 g0 g1:ℂ):
    mixedEight (fun s t u=>blockPolynomial (s*a) (s*b) (t*f+u*g)
      (s*a0) (s*a1) (s*b0) (s*b1) (t*f0+u*g0) (t*f1+u*g1))=
      a*(f0*g0-f1*g1)+b*(f0*g1+f1*g0)+
      (a0+b1)*(f*g0+g*f0)+(b0-a1)*(f*g1+g*f1):=by
  unfold mixedEight blockPolynomial
  ring

def phasedCubic(p q u v:ℝ)(x:Vec):ℂ:=
  let γ:=wavePhase (rvec p q) x
  let P:=wavePhase (pvec p) x
  let Q:=wavePhase (qvec q) x
  let a:=(-2*(p:ℂ)*q)*γ
  let b:=((p:ℂ)^2-(q:ℂ)^2)*γ
  mixedEight (fun s t w=>blockPolynomial (s*a) (s*b) (t*u*P+w*v*Q)
      (s*(-p)*Complex.I*a) (s*(-q)*Complex.I*a)
      (s*(-p)*Complex.I*b) (s*(-q)*Complex.I*b)
      (t*p*Complex.I*u*P) (w*q*Complex.I*v*Q))

theorem actual_phased_cubic(p q u v:ℝ)(x:Vec):
    phasedCubic p q u v x=((p*q*(q^2-p^2)*u*v:ℝ):ℂ):=by
  unfold phasedCubic
  dsimp only
  have E:=actual_phase_conservation (pvec p) (qvec q) x
  change wavePhase (rvec p q) x*wavePhase (pvec p) x*wavePhase (qvec q) x=1 at E
  have A:(fun s t w:ℂ=>blockPolynomial (s*((-2*(p:ℂ)*q)*wavePhase (rvec p q) x))
      (s*(((p:ℂ)^2-(q:ℂ)^2)*wavePhase (rvec p q) x)) (t*u*wavePhase (pvec p) x+w*v*wavePhase (qvec q) x)
      (s*(-(p:ℂ))*Complex.I*((-2*(p:ℂ)*q)*wavePhase (rvec p q) x))
      (s*(-(q:ℂ))*Complex.I*((-2*(p:ℂ)*q)*wavePhase (rvec p q) x))
      (s*(-(p:ℂ))*Complex.I*(((p:ℂ)^2-(q:ℂ)^2)*wavePhase (rvec p q) x))
      (s*(-(q:ℂ))*Complex.I*(((p:ℂ)^2-(q:ℂ)^2)*wavePhase (rvec p q) x))
      (t*p*Complex.I*u*wavePhase (pvec p) x) (w*q*Complex.I*v*wavePhase (qvec q) x))=
      (fun s t w:ℂ=>blockPolynomial (s*((-2*(p:ℂ)*q)*wavePhase (rvec p q) x))
      (s*(((p:ℂ)^2-(q:ℂ)^2)*wavePhase (rvec p q) x)) (t*((u:ℂ)*wavePhase (pvec p) x)+w*((v:ℂ)*wavePhase (qvec q) x))
      (s*((-(p:ℂ))*Complex.I*((-2*(p:ℂ)*q)*wavePhase (rvec p q) x)))
      (s*((-(q:ℂ))*Complex.I*((-2*(p:ℂ)*q)*wavePhase (rvec p q) x)))
      (s*((-(p:ℂ))*Complex.I*(((p:ℂ)^2-(q:ℂ)^2)*wavePhase (rvec p q) x)))
      (s*((-(q:ℂ))*Complex.I*(((p:ℂ)^2-(q:ℂ)^2)*wavePhase (rvec p q) x)))
      (t*((p:ℂ)*Complex.I*u*wavePhase (pvec p) x)+w*0)
      (t*0+w*((q:ℂ)*Complex.I*v*wavePhase (qvec q) x))):=by funext s t w;unfold blockPolynomial;ring
  rw [A,block_mixed]
  push_cast
  calc _=-(Complex.I*Complex.I)*(p*q*(q^2-p^2)*u*v:ℂ)*
      (wavePhase (rvec p q) x*wavePhase (pvec p) x*wavePhase (qvec q) x):=by ring
       _=_:=by rw [Complex.I_mul_I,E];ring
#print axioms actual_pure_metric
#print axioms actual_real_polynomial
#print axioms actual_phased_cubic
end AdS5CFT4.Gauge.TTTWard
