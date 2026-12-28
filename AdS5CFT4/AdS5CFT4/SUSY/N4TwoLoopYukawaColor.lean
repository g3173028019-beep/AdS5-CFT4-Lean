import AdS5CFT4.Perturbative.SudakovStructureChords
/-! Actual adjoint Weyl-colour generator in a trace-normalized
Hermitian SU(N) basis. The same concrete structure constant
matrices enter the SUSY Yukawa tensor. Its conjugation and
quadratic trace are derived from finite-colour trace identities,
not a planar approximation. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators
open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.SudakovColor AdS5CFT4.Perturbative.ThermalHard
open scoped Matrix
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
def colorYukawa(B:TraceBasis N ι)(a:ι):Matrix ι ι ℂ:=indexAdj B (B.T a)
theorem colorYukawa_skew(B:TraceBasis N ι)(a:ι):(colorYukawa B a)ᵀ= -colorYukawa B a:=by
 unfold colorYukawa
 rw [indexAdj_generator,Matrix.transpose_smul,vertex_transpose,smul_neg]
theorem colorYukawa_hermitian(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)(a:ι):
 (colorYukawa B a)ᴴ=colorYukawa B a:=by
 ext b c
 change star (2*(B.T c*bracket (B.T a) (B.T b)).trace)=
   2*(B.T b*bracket (B.T a) (B.T c)).trace
 rw [star_mul,show star (2:ℂ)=2 by simp,←Matrix.trace_conjTranspose]
 unfold bracket
 rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,herm,herm,herm]
 simp only [sub_mul,mul_sub,Matrix.trace_sub,Matrix.mul_assoc]
 rw [Matrix.trace_mul_comm (B.T a) (B.T b*B.T c)]
 simp only [Matrix.mul_assoc]
 ring
theorem colorYukawa_trace_sq(h:0<N)(B:TraceBasis N ι)(a:ι):
 Matrix.trace (colorYukawa B a*colorYukawa B a)=(N:ℂ):=by
 have E:insertion (B.T a)=embedMat B (colorYukawa B a):=actual_adjoint_factor h B (B.T a)
 calc
  _=(insertion (B.T a)*insertion (B.T a)).trace:=by
   rw [E,embedMat_mul,embedMat_trace]
  _=_:=by rw [insertion_trace_pair,B.traceless,B.orthogonal,if_pos rfl];ring
#print axioms colorYukawa_skew
#print axioms colorYukawa_hermitian
#print axioms colorYukawa_trace_sq
end AdS5CFT4.SUSY.TwoLoop
