import AdS5CFT4.Protected.SO6TwentySingletMoments
/-! The actual R-singlet O2-product normalization and nonzero
spectral variance. One-loop source rows apply to true traceless
matrix evaluations. Reduction to isolated eigenstates has not
been assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def projector20(s t u v:Fin 6):ℂ:=
 (delta s u*delta t v+delta s v*delta t u)/2-delta s t*delta u v/6
theorem projector_trace:(∑s:Fin 6,∑t:Fin 6,projector20 s t s t)=20:=by
 norm_num [Fin.sum_univ_succ,projector20,delta]

theorem genuine_vertex_read
 (φ:SixSinglet.P (Fin N)→+*ℂ)
 (tracefree:∀s:Fin 6,φ (AdS5CFT4.Perturbative.SO6.Gauss.field s).trace=0):
 φ (SixSinglet.fullVertex SixSinglet.E2)-φ (SixSinglet.fullVertex SixSinglet.C2)/6=
 16*(φ SixSinglet.A-φ SixSinglet.B):=by
 have R:=SixSinglet.actual_four_rows φ tracefree
 rw [R.2.2.1,R.2.2.2,map_sub]
 ring

theorem real_moment_determinant(n:ℝ)(h:2≤n):m2 n*m0 n-m1 n^2>0:=by
 have A:0<n^2-1:=by nlinarith
 have B:0<9*n^2-11:=by nlinarith
 have C:0<n^2:=by positivity
 have J:m2 n*m0 n-m1 n^2=2457600*n^2*(n^2-1)^2*(9*n^2-11)/3:=by
   unfold m0 m1 m2;ring
 rw [J]
 positivity

theorem not_single_eigenstate(B:TraceBasis N ι)(H:HermitianColor B)(hN:2≤N):
 ¬∃a:ℂ,linearState B twentyImage=C a*linearState B twentySource:=by
 have M:=measured_moments B H (by omega)
 rintro ⟨a,E⟩
 have A:=M.2.1
 rw [E,inner_scalarR,M.1] at A
 have B0:=M.2.2
 rw [E,inner_scalarL,inner_scalarR,M.1] at B0
 have J:conj a*(m0 N:ℂ)=(m1 N:ℂ):=by
   have P:=congrArg (conj :ℂ→ℂ) A
   simpa [map_mul] using P
 have L:(m2 N:ℂ)*(m0 N:ℂ)=(m1 N:ℂ)^2:=by
   rw [←B0,←A];
   calc
     _ = (a*(m0 N:ℂ))*(conj a*(m0 N:ℂ)):=by ring
     _ = _ :=by rw [J,←A,pow_two]
 have R:=real_moment_determinant N (by exact_mod_cast hN)
 have T:(m2 N)*(m0 N)=(m1 N)^2:=by exact_mod_cast L
 linarith

/-- The bare quartic R-singlet channel at leading order. The
original physical coupling factor g² multiplying D₂ and the
usual analytic U^{Δ/2} expansion supply the first logarithm. -/
theorem normalized_log_coefficient(n:ℝ)(h:2≤n)(g:ℝ):
 g^2/2*m1 n/(80*(n^2-1)^2)= -16*g^2*n/(n^2-1):=by
 have A:n^2-1≠0:=by nlinarith
 unfold m1
 field_simp [A];ring

#print axioms projector_trace
#print axioms genuine_vertex_read
#print axioms not_single_eigenstate
#print axioms normalized_log_coefficient
end AdS5CFT4.Protected.RectangularGram
