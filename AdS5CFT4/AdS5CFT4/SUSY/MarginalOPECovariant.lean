import AdS5CFT4.SUSY.MarginalOPEJets

/-! In each literal physical eigenbasis, the derivative of
a normalized OPE is resolved into direct tensor insertion,
three off-diagonal spectral gap sums, and the diagonal
eigenvector phase connection. The latter must not simply
be discarded when complex normalized states are used. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpectral
open Finset Complex Filter
open scoped Topology
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

def phaseConnection(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    (a:I)(b:J)(c:K):ℂ:=
  star (A.v1 0 a)+B.v1 0 b+C.v1 0 c

def mixingRead(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    (a:I)(b:J)(c:K)(EA:I→ℝ)(EB:J→ℝ)(EC:K→ℝ)
    (T:I→J→K→ℂ):ℂ:=
  (∑i∈univ.erase a,star (A.H1 0 i a)/((EA a:ℂ)-(EA i:ℂ))*T i b c)+
  (∑j∈univ.erase b,T a j c*(B.H1 0 j b/((EB b:ℂ)-(EB j:ℂ))))+
  (∑k∈univ.erase c,T a b k*(C.H1 0 k c/((EC c:ℂ)-(EC k:ℂ))))

theorem actual_OPE_resolved(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    {a:I}{b:J}{c:K}{EA:I→ℝ}{EB:J→ℝ}{EC:K→ℝ}
    (FA:InitialFrame A a EA)(FB:InitialFrame B b EB)(FC:InitialFrame C c EC)
    (T:ℝ→I→J→K→ℂ)(dT:I→J→K→ℂ):
    OPEjet A B C T dT=
      dT a b c+mixingRead A B C a b c EA EB EC (T 0)+
        phaseConnection A B C a b c*T 0 a b c:=by
  rw [actual_OPEjet_read A B C FA FB FC]
  have X:=sum_erase_add (s:=univ) (f:=fun i=>star (A.v1 0 i)*T 0 i b c) (mem_univ a)
  have Y:=sum_erase_add (s:=univ) (f:=fun j=>T 0 a j c*B.v1 0 j) (mem_univ b)
  have Z:=sum_erase_add (s:=univ) (f:=fun k=>T 0 a b k*C.v1 0 k) (mem_univ c)
  rw [←X,←Y,←Z]
  have AX:(∑i∈univ.erase a,star (A.v1 0 i)*T 0 i b c)=
      ∑i∈univ.erase a,star (A.H1 0 i a)/((EA a:ℂ)-(EA i:ℂ))*T 0 i b c:=by
    apply sum_congr rfl
    intro i hi
    rw [actual_offdiag_vector A FA (mem_erase.mp hi).1]
    simp only [star_div₀,star_sub,Complex.star_def,Complex.conj_ofReal]
  have BX:(∑j∈univ.erase b,T 0 a j c*B.v1 0 j)=
      ∑j∈univ.erase b,T 0 a j c*(B.H1 0 j b/((EB b:ℂ)-(EB j:ℂ))):=by
    apply sum_congr rfl
    intro j hj
    rw [actual_offdiag_vector B FB (mem_erase.mp hj).1]
  have CX:(∑k∈univ.erase c,T 0 a b k*C.v1 0 k)=
      ∑k∈univ.erase c,T 0 a b k*(C.H1 0 k c/((EC c:ℂ)-(EC k:ℂ))):=by
    apply sum_congr rfl
    intro k hk
    rw [actual_offdiag_vector C FC (mem_erase.mp hk).1]
  rw [AX,BX,CX]
  unfold mixingRead phaseConnection
  ring

theorem actual_resolved_OPE_derivative(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    {a:I}{b:J}{c:K}{EA:I→ℝ}{EB:J→ℝ}{EC:K→ℝ}
    (FA:InitialFrame A a EA)(FB:InitialFrame B b EB)(FC:InitialFrame C c EC)
    (T:ℝ→I→J→K→ℂ)(dT:I→J→K→ℂ)
    (D:∀i j k,HasDerivAt (fun t=>T t i j k) (dT i j k) 0):
    HasDerivAt (OPEread A B C T)
      (dT a b c+mixingRead A B C a b c EA EB EC (T 0)+
        phaseConnection A B C a b c*T 0 a b c) 0:=by
  rw [←actual_OPE_resolved A B C FA FB FC]
  exact actual_OPE_derivative A B C T dT D

/-- Actual normalized state norm in the chosen fixed measured
orthonormal frame. Constancy of the physical norm implies
the selected diagonal first eigenvector jet is purely
imaginary: the phase connection has no real component. -/
theorem actual_phase_imaginary(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)
    (N:∀ᶠ t in 𝓝 0,(∑i,star (P.v t i)*P.v t i)=1):
    (P.v1 0 a).re=0:=by
  have V:=P.v_first.self_of_nhds
  have T(i:I):HasDerivAt (fun t=>star (P.v t i)*P.v t i)
      (star (P.v1 0 i)*P.v 0 i+star (P.v 0 i)*P.v1 0 i) 0:=
    ((Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt 0 (V i)).mul (V i)
  have Q:=HasDerivAt.sum (u:=univ) (fun i _=>T i)
  have R:HasDerivAt (fun t=>∑i,star (P.v t i)*P.v t i)
      (star (P.v1 0 a)+P.v1 0 a) 0:=by
    convert Q using 1
    · funext t;simp only [Finset.sum_apply]
    · rw [sum_add_distrib]
      simp only [F.vector,apply_ite,star_one,star_zero,ite_mul,mul_ite,mul_one,one_mul,mul_zero,zero_mul]
      simp
  have Z:=R.unique ((hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq N)
  have E:=congrArg Complex.re Z
  simp [Complex.star_def] at E
  linarith

theorem total_phase_imaginary(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    {a:I}{b:J}{c:K}{EA:I→ℝ}{EB:J→ℝ}{EC:K→ℝ}
    (FA:InitialFrame A a EA)(FB:InitialFrame B b EB)(FC:InitialFrame C c EC)
    (NA:∀ᶠ t in 𝓝 0,(∑i,star (A.v t i)*A.v t i)=1)
    (NB:∀ᶠ t in 𝓝 0,(∑i,star (B.v t i)*B.v t i)=1)
    (NC:∀ᶠ t in 𝓝 0,(∑i,star (C.v t i)*C.v t i)=1):
    (phaseConnection A B C a b c).re=0:=by
  simp [phaseConnection,Complex.star_def,actual_phase_imaginary A FA NA,
    actual_phase_imaginary B FB NB,actual_phase_imaginary C FC NC]

#print axioms actual_resolved_OPE_derivative
#print axioms actual_phase_imaginary
#print axioms total_phase_imaginary
end AdS5CFT4.SUSY.MarginalSpectral
