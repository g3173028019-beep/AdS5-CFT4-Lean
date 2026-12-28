import AdS5CFT4.SUSY.MarginalSpectralCurvature

/-! Actual normalized trilinear spectral read along a marginal
parameter in three fixed measured orthonormal packet frames.
The renormalized trilinear tensor and its actual derivative
are inputs, rather than an assumption that only eigenvector
mixing contributes. One bra is conjugate-linear. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpectral
open Finset Complex Filter
open scoped Topology
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]

def OPEread (A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    (T:ℝ→I→J→K→ℂ)(t:ℝ):ℂ:=
  ∑i,∑j,∑k,star (A.v t i)*T t i j k*B.v t j*C.v t k

def OPEjet (A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    (T:ℝ→I→J→K→ℂ)(dT:I→J→K→ℂ):ℂ:=
  ∑i,∑j,∑k,
    (star (A.v1 0 i)*T 0 i j k*B.v 0 j*C.v 0 k+
    star (A.v 0 i)*dT i j k*B.v 0 j*C.v 0 k+
    star (A.v 0 i)*T 0 i j k*B.v1 0 j*C.v 0 k+
    star (A.v 0 i)*T 0 i j k*B.v 0 j*C.v1 0 k)

theorem actual_OPE_derivative(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    (T:ℝ→I→J→K→ℂ)(dT:I→J→K→ℂ)
    (D:∀i j k,HasDerivAt (fun t=>T t i j k) (dT i j k) 0):
    HasDerivAt (OPEread A B C T) (OPEjet A B C T dT) 0:=by
  have AV:=A.v_first.self_of_nhds
  have BV:=B.v_first.self_of_nhds
  have CV:=C.v_first.self_of_nhds
  have AJ(i:I):HasDerivAt (fun t=>star (A.v t i)) (star (A.v1 0 i)) 0:=
    (Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt 0 (AV i)
  have E(i:I)(j:J)(k:K):HasDerivAt
      (fun t=>star (A.v t i)*T t i j k*B.v t j*C.v t k)
      (star (A.v1 0 i)*T 0 i j k*B.v 0 j*C.v 0 k+
      star (A.v 0 i)*dT i j k*B.v 0 j*C.v 0 k+
      star (A.v 0 i)*T 0 i j k*B.v1 0 j*C.v 0 k+
      star (A.v 0 i)*T 0 i j k*B.v 0 j*C.v1 0 k) 0:=by
    convert (((AJ i).mul (D i j k)).mul (BV j)).mul (CV k) using 1
    simp only [Pi.mul_apply]
    ring
  have R:=HasDerivAt.sum (u:=univ) (fun i _=>HasDerivAt.sum (u:=univ)
    (fun j _=>HasDerivAt.sum (u:=univ) (fun k _=>E i j k)))
  unfold OPEread OPEjet
  convert R using 1
  funext t
  simp only [Finset.sum_apply]

section InitialRead
variable [DecidableEq I][DecidableEq J][DecidableEq K]

theorem actual_OPE_at_zero(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    {a:I}{b:J}{c:K}{EA:I→ℝ}{EB:J→ℝ}{EC:K→ℝ}
    (FA:InitialFrame A a EA)(FB:InitialFrame B b EB)(FC:InitialFrame C c EC)
    (T:ℝ→I→J→K→ℂ):OPEread A B C T 0=T 0 a b c:=by
  unfold OPEread
  simp only [FA.vector,FB.vector,FC.vector,apply_ite,star_one,star_zero,
    ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  simp

theorem actual_OPEjet_read(A:SpectralPath I)(B:SpectralPath J)(C:SpectralPath K)
    {a:I}{b:J}{c:K}{EA:I→ℝ}{EB:J→ℝ}{EC:K→ℝ}
    (FA:InitialFrame A a EA)(FB:InitialFrame B b EB)(FC:InitialFrame C c EC)
    (T:ℝ→I→J→K→ℂ)(dT:I→J→K→ℂ):
    OPEjet A B C T dT=
      (∑i,star (A.v1 0 i)*T 0 i b c)+dT a b c+
      (∑j,T 0 a j c*B.v1 0 j)+(∑k,T 0 a b k*C.v1 0 k):=by
  unfold OPEjet
  simp only [sum_add_distrib]
  simp [FA.vector,FB.vector,FC.vector,apply_ite,ite_mul,mul_ite]

end InitialRead
#print axioms actual_OPE_derivative
#print axioms actual_OPE_at_zero
#print axioms actual_OPEjet_read
end AdS5CFT4.SUSY.MarginalSpectral
