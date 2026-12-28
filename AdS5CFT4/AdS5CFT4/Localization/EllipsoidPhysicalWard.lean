import AdS5CFT4.Localization.EllipsoidSpectralWard
import AdS5CFT4.Localization.EllipsoidLogCoordinate
/-! # Exact b-coordinate perturbative spectral Ward combinations
Transport the actual derivative relations of the original
Upsilon log pair to b=e^s; prove the necessary evenness and
smoothness rather than substituting a presumed derivative table.
At b=1,m=0 this yields precisely the two selected root-kernel
combinations of arXiv:2008.02713 B.7, including the −15 coefficient.
This is pointwise in the positive spectral parameter and the
actual Cartan gap. Global partition differentiation and
unregulated counterterms are not replaced by these pointwise
identities.
-/
open Real
noncomputable section
set_option maxHeartbeats 120000
namespace AdS5CFT4.Localization.EllipsoidPhysicalWard
open EllipsoidSpectralWard EllipsoidLogKernel EllipsoidLogCoordinate

def physical(w z b m:ℝ):ℝ:=realKernel w z (log b) m

theorem s_smooth {w:ℝ}(W:0<w)(z m:ℝ)(n:ℕ):ContDiff ℝ n (fun s ↦realKernel w z s m):=by
  unfold realKernel
  have H:ContDiff ℝ n (fun s ↦h w z*invDen w s):=contDiff_const.mul (inv_smooth W n)
  have A:ContDiff ℝ n (fun s ↦c w*(cosh s^2+m^2)):=by fun_prop
  have C:ContDiff ℝ n (fun s:ℝ ↦cosh (2*w*cosh s)-cos (2*w*m)):=by fun_prop
  exact A.sub (H.mul C)

theorem s_even(w z m:ℝ):Function.Even (fun s ↦realKernel w z s m):=by
  intro s
  unfold realKernel invDen den
  simp only [neg_neg,cosh_neg]
  rw [mul_comm (sinh (w*exp (-s))) (sinh (w*exp s))]

theorem inner_smooth {w:ℝ}(W:0<w)(z:ℝ)(n:ℕ):
    ContDiff ℝ n (fun s ↦iteratedDeriv 2 (realKernel w z s) 0):=by
  simp_rw [mass_second W]
  exact contDiff_const.sub ((contDiff_const.mul (inv_smooth W n)).mul contDiff_const)

theorem inner_even {w:ℝ}(W:0<w)(z:ℝ):
    Function.Even (fun s ↦iteratedDeriv 2 (realKernel w z s) 0):=by
  intro s
  simp_rw [mass_second W,invDen,den]
  rw [neg_neg,mul_comm (sinh (w*exp (-s))) (sinh (w*exp s))]

theorem bsecond {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 2 (fun b ↦physical w z b 0) 1=
      iteratedDeriv 2 (fun s ↦realKernel w z s 0) 0:=by
  exact even_second (f:=fun s:ℝ ↦realKernel w z s 0) (s_smooth W z 0) (s_even w z 0)

theorem bfourth {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 4 (fun b ↦physical w z b 0) 1=
      iteratedDeriv 4 (fun s ↦realKernel w z s 0) 0+
      11*iteratedDeriv 2 (fun s ↦realKernel w z s 0) 0:=by
  exact even_fourth (f:=fun s:ℝ ↦realKernel w z s 0) (s_smooth W z 0) (s_even w z 0)

theorem bmixed {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 2 (fun b ↦iteratedDeriv 2 (physical w z b) 0) 1=
      iteratedDeriv 2 (fun s ↦iteratedDeriv 2 (realKernel w z s) 0) 0:=by
  exact even_second (f:=fun s:ℝ ↦iteratedDeriv 2 (realKernel w z s) 0) (inner_smooth W z) (inner_even W z)

theorem second_physical {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 2 (fun b ↦physical w z b 0) 1=
      iteratedDeriv 2 (physical w z 1) 0:=by
  rw [bsecond W,second_ward W]
  have E:physical w z 1=realKernel w z 0:=by unfold physical;rw [log_one]
  rw [E]

theorem fourth_physical {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 4 (fun b ↦physical w z b 0) 1+
      iteratedDeriv 4 (physical w z 1) 0-
      6*iteratedDeriv 2 (fun b ↦iteratedDeriv 2 (physical w z b) 0) 1-
      15*iteratedDeriv 2 (fun b ↦physical w z b 0) 1=0:=by
  rw [bfourth W,bmixed W,bsecond W]
  have E:physical w z 1=realKernel w z 0:=by unfold physical;rw [log_one]
  rw [E]
  linarith only [fourth_ward W z]

#print axioms second_physical
#print axioms fourth_physical
end AdS5CFT4.Localization.EllipsoidPhysicalWard
