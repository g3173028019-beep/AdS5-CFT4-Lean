import AdS5CFT4.Moduli.LLMTraceGaussianIsometry
import AdS5CFT4.Protected.TracelessRadical
import Mathlib.Data.Nat.Choose.Sum
/-! # Exact trace subtraction on the common trace algebra at any winding
The center is removed *inside each trace* before passing to the fermion
determinant. Expanding a matrix power after translation by a scalar matrix
constructs a common trace-letter representative on both sides. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.Center
open Matrix MvPolynomial Finset
open AdS5CFT4.Moduli.LLM.Radial
open AdS5CFT4.Moduli.LLM.Edge (monomialTrace)
open AdS5CFT4.Protected.TraceSplit (tr mat)
open scoped BigOperators
def offset(N:ℕ):Letters:= -(C ((N:ℂ)⁻¹)*X 1)
def shiftedLetter(N k:ℕ):Letters:=∑j∈range (k+1),X j*offset N^(k-j)*(k.choose j:Letters)
def shifted(N:ℕ):Letters→ₐ[ℂ]Letters:=aeval (shiftedLetter N)
lemma matrix_binomial {R:Type*}[CommRing R]{N:ℕ}(A:Matrix (Fin N) (Fin N) R)(c:R)(k:ℕ):
 ((A+c • 1)^k).trace=∑j∈range (k+1),(A^j).trace*c^(k-j)*(k.choose j:R):=by
 have h:Commute A (c • (1:Matrix (Fin N) (Fin N) R)):=(Commute.one_right A).smul_right c
 rw [h.add_pow,Matrix.trace_sum]
 apply sum_congr rfl;intro j _
 rw [←nsmul_eq_mul' (A^j*(c • (1:Matrix (Fin N) (Fin N) R))^(k-j))]
 have T (d:ℕ)(B:Matrix (Fin N) (Fin N) R):(d • B).trace=d • B.trace:=map_nsmul (Matrix.traceAddMonoidHom (Fin N) R) d B
 rw [T];simp [smul_pow,mul_smul_comm,Matrix.trace_smul,nsmul_eq_mul] <;> ring
lemma full_offset (N:ℕ):M N (offset N)= -(C ((N:ℂ)⁻¹)*Traceless.traceCoord N):=by
 simp [offset,mc,tr,mat,Traceless.traceCoord,Matrix.trace]
lemma diagonal_offset (N:ℕ):E N (offset N)= -(C ((N:ℂ)⁻¹)*Traceless.total N):=by
 simp [offset,ec,monomialTrace,Traceless.total]
lemma matrix_read(N:ℕ):(Traceless.project N).toRingHom.mapMatrix (mat N)=mat N+M N (offset N) • 1:=by
 ext i j;rw [full_offset]
 by_cases h:i=j
 · subst j;simp [RingHom.mapMatrix_apply,mat,Traceless.project,sub_eq_add_neg]
 · simp [RingHom.mapMatrix_apply,mat,Traceless.project,h,Matrix.one_apply_ne]
lemma projected_trace(N k:ℕ):Traceless.project N (tr N k)=M N (shiftedLetter N k):=by
 have h:=AddMonoidHom.map_trace (Traceless.project N) ((mat N)^k)
 change Traceless.project N (tr N k)=((Traceless.project N).toRingHom.mapMatrix ((mat N)^k)).trace at h
 rw [h,map_pow,matrix_read,matrix_binomial]
 simp [shiftedLetter,tr]
lemma projected_cartan(N k:ℕ):Traceless.projectDiag N (monomialTrace N k)=E N (shiftedLetter N k):=by
 unfold monomialTrace shiftedLetter
 simp only [map_sum,map_pow,map_mul,cartan_letter,map_natCast,Traceless.projectDiag,aeval_X,diagonal_offset]
 simp_rw [sub_eq_add_neg,add_pow]
 rw [sum_comm];apply sum_congr rfl;intro j _
 unfold monomialTrace;simp [sum_mul]
theorem all_matrix(N:ℕ)(p:Letters):Traceless.project N (M N p)=M N (shifted N p):=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [mc,shifted,Traceless.project]
 | add a b ha hb=>simp [ha,hb]
 | mul_X a k ha=>simp [map_mul,ha,shifted,projected_trace]
theorem all_cartan(N:ℕ)(p:Letters):Traceless.projectDiag N (E N p)=E N (shifted N p):=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [ec,shifted,Traceless.projectDiag]
 | add a b ha hb=>simp [ha,hb]
 | mul_X a k ha=>simp [map_mul,ha,shifted,projected_cartan]
end AdS5CFT4.Protected.WickReal.Center
#print axioms AdS5CFT4.Protected.WickReal.Center.all_matrix
#print axioms AdS5CFT4.Protected.WickReal.Center.all_cartan
