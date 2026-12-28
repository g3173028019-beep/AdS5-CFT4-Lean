import AdS5CFT4.SUSY.MarginalOPECovariant
import AdS5CFT4.SUSY.MarginalSpectralRead

/-! Actual scalar-primary normalized OPE response with the
physical raw dimension-four marginal cylinder matrix elements.
The direct renormalized insertion dT is retained. Normalized
ray phases affect the complex amplitude only; its squared
norm has an independently derived phase-free response. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpectral
open Finset Complex Real Filter
open scoped Topology
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

def sourceMix (a:I)(b:J)(c:K)(EA:I→ℝ)(EB:J→ℝ)(EC:K→ℝ)
    (SA:I→I→ℂ)(SB:J→J→ℂ)(SC:K→K→ℂ)(T:I→J→K→ℂ):ℂ:=
  (∑i∈univ.erase a,star (SA i a)/((EA a:ℂ)-(EA i:ℂ))*T i b c)+
  (∑j∈univ.erase b,T a j c*(SB j b/((EB b:ℂ)-(EB j:ℂ))))+
  (∑k∈univ.erase c,T a b k*(SC k c/((EC c:ℂ)-(EC k:ℂ))))

lemma physical_mix_read(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    (a:I)(b:J)(c:K)(EA:I→ℝ)(EB:J→ℝ)(EC:K→ℝ)(T:I→J→K→ℂ)
    (SA:I→I→ℂ)(SB:J→J→ℂ)(SC:K→K→ℂ)
    (RA:∀i j,A.H1 0 i j= -cylinderTransition (SA i j))
    (RB:∀i j,B.H1 0 i j= -cylinderTransition (SB i j))
    (RC:∀i j,C.H1 0 i j= -cylinderTransition (SC i j)):
    mixingRead A B C a b c EA EB EC T=
      -(2*π^2:ℝ) • sourceMix a b c EA EB EC SA SB SC T:=by
  unfold mixingRead sourceMix
  simp_rw [RA,RB,RC,actual_cylinder_read]
  let q:ℂ:= -(2*π^2:ℝ)
  have L(i:I):star (-((2*π^2:ℝ) • SA i a))/((EA a:ℂ)-(EA i:ℂ))*T i b c=
      q*(star (SA i a)/((EA a:ℂ)-(EA i:ℂ))*T i b c):=by
    simp [q,Algebra.smul_def,Complex.star_def]
    ring
  have M(j:J):T a j c*((-((2*π^2:ℝ) • SB j b))/((EB b:ℂ)-(EB j:ℂ)))=
      q*(T a j c*(SB j b/((EB b:ℂ)-(EB j:ℂ)))):=by
    simp [q,Algebra.smul_def]
    ring
  have R(k:K):T a b k*((-((2*π^2:ℝ) • SC k c))/((EC c:ℂ)-(EC k:ℂ)))=
      q*(T a b k*(SC k c/((EC c:ℂ)-(EC k:ℂ)))):=by
    simp [q,Algebra.smul_def]
    ring
  simp_rw [L,M,R,←mul_sum]
  change _=q*_
  ring

theorem actual_normSq_jet {f:ℝ→ℂ}{d:ℂ}(H:HasDerivAt f d 0):
    HasDerivAt (fun t=>Complex.normSq (f t)) (2*(star (f 0)*d).re) 0:=by
  have A:HasDerivAt (fun t=>(f t).re) d.re 0:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 H
  have B:HasDerivAt (fun t=>(f t).im) d.im 0:=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 H
  convert (A.pow 2).add (B.pow 2) using 1
  · funext t
    simp [Complex.normSq_apply,pow_two]
  · simp [Complex.mul_re,Complex.star_def]
    ring

theorem physical_OPE_norm_derivative(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    {a:I}{b:J}{c:K}{EA:I→ℝ}{EB:J→ℝ}{EC:K→ℝ}
    (FA:InitialFrame A a EA)(FB:InitialFrame B b EB)(FC:InitialFrame C c EC)
    (T:ℝ→I→J→K→ℂ)(dT:I→J→K→ℂ)
    (DT:∀i j k,HasDerivAt (fun t=>T t i j k) (dT i j k) 0)
    (NA:∀ᶠ t in 𝓝 0,(∑i,star (A.v t i)*A.v t i)=1)
    (NB:∀ᶠ t in 𝓝 0,(∑i,star (B.v t i)*B.v t i)=1)
    (NC:∀ᶠ t in 𝓝 0,(∑i,star (C.v t i)*C.v t i)=1)
    (SA:I→I→ℂ)(SB:J→J→ℂ)(SC:K→K→ℂ)
    (RA:∀i j,A.H1 0 i j= -cylinderTransition (SA i j))
    (RB:∀i j,B.H1 0 i j= -cylinderTransition (SB i j))
    (RC:∀i j,C.H1 0 i j= -cylinderTransition (SC i j)):
    HasDerivAt (fun t=>Complex.normSq (OPEread A B C T t))
      (2*(star (T 0 a b c)*(dT a b c-(2*π^2:ℝ) • sourceMix a b c EA EB EC SA SB SC (T 0))).re) 0:=by
  have D:=actual_normSq_jet (actual_resolved_OPE_derivative A B C FA FB FC T dT DT)
  rw [actual_OPE_at_zero A B C FA FB FC,physical_mix_read A B C a b c EA EB EC (T 0)
    SA SB SC RA RB RC] at D
  have P:=total_phase_imaginary A B C FA FB FC NA NB NC
  convert D using 1
  simp only [neg_smul,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.sub_re,Complex.sub_im,P,zero_mul,zero_sub,zero_add]
  ring

#print axioms physical_mix_read
#print axioms physical_OPE_norm_derivative
end AdS5CFT4.SUSY.MarginalSpectral
