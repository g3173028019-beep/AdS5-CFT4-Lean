import AdS5CFT4.Protected.CubicColorJordanEntries

/-! Four cubic Wick vertices: the two color-connected network types.
All edge sums run over the actual ordered matrix coordinates, with
explicit opposite transpose at the other end of a Gaussian line.
The color factors below are evaluated by compressed Jordan traces. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Finset Matrix
variable {N:ℕ}

def pairKernel(i j:I N):ℂ:=∑u:I N,∑v:I N,D i v (swap u)*D (swap j) u (swap v)
def triangleKernel(i j k:I N):ℂ:=∑u:I N,∑w:I N,∑v:I N,
 D i v (swap u)*D j w (swap v)*D k u (swap w)

def colorNorm(N:ℕ):ℂ:=∑i:I N,pairKernel i i
def doubleNetwork(N:ℕ):ℂ:=∑i:I N,∑j:I N,pairKernel i j*pairKernel j i
def tetraNetwork(N:ℕ):ℂ:=∑i:I N,∑j:I N,∑k:I N,D i k (swap j)*triangleKernel (swap i) j (swap k)

def factor2(N:ℕ):ℂ:=((N:ℂ)^2-4)/(2*N)
def factor3(N:ℕ):ℂ:=((N:ℂ)^2-12)/(4*N)

lemma pairKernel_trace(i j:I N):pairKernel i j=trace (projected (T i)*projected (T (swap j))):=by
 simp only [pairKernel,trace,diag_apply,Matrix.mul_apply,projected_entry,D]

lemma triangleKernel_trace(i j k:I N):triangleKernel i j k=trace (projected (T i)*projected (T j)*projected (T k)):=by
 simp only [triangleKernel,trace,diag_apply,Matrix.mul_apply,sum_mul,projected_entry,D]

lemma actual_pair(hN:N≠0)(i j:I N):pairKernel i j=factor2 N*traceless N j i:=by
 rw [pairKernel_trace,projected_trace_two hN _ _ (T_trace hN _) (T_trace hN _),factor2,traceless_entry hN]

lemma actual_triangle(hN:N≠0)(i j k:I N):triangleKernel i j k=factor3 N*D i j k:=by
 rw [triangleKernel_trace,projected_trace_three hN _ _ _ (T_trace hN _) (T_trace hN _) (T_trace hN _),factor3,D]

/-- Pair contraction of two real polarized trace cubics. -/
theorem actual_color_norm(hN:N≠0):colorNorm N=factor2 N*((N:ℂ)^2-1):=by
 rw [colorNorm];simp_rw [actual_pair hN,←mul_sum]
 change factor2 N*trace (traceless N)=_
 rw [trace_traceless hN]

/-- Four vertices, with two opposite double lines and two opposite single lines. -/
theorem actual_double_network(hN:N≠0):doubleNetwork N=(factor2 N)^2*((N:ℂ)^2-1):=by
 rw [doubleNetwork];simp_rw [actual_pair hN]
 have E(i j:I N):factor2 N*traceless N j i*(factor2 N*traceless N i j)=
   (factor2 N)^2*(traceless N i j*traceless N j i):=by ring
 simp_rw [E,←mul_sum]
 change (factor2 N)^2*trace (traceless N*traceless N)=_
 rw [trace_projector_idem hN,trace_traceless hN]

/-- Genuine tetrahedron: every edge appears once, with its dual at the other
vertex. Contraction of the three lower vertices is the measured color triangle. -/
theorem actual_tetra_network(hN:N≠0):tetraNetwork N=factor3 N*colorNorm N:=by
 rw [tetraNetwork];simp_rw [actual_triangle hN]
 have E(i j k:I N):D i k (swap j)*(factor3 N*D (swap i) j (swap k))=
   factor3 N*(D i k (swap j)*D (swap i) j (swap k)):=by ring
 simp_rw [E,←mul_sum]
 rfl

#print axioms actual_color_norm
#print axioms actual_double_network
#print axioms actual_tetra_network
end AdS5CFT4.Protected.CubicColor
