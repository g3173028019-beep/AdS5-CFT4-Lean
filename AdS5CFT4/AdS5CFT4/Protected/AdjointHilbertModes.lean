import AdS5CFT4.Protected.NumberPrimaryNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
/-! # Actual U(N) and traceless SU(N) oscillator coordinates
The complex trace-free matrices form the kernel of the diagonal trace,
a codimension-one Hilbert subspace when N>0. An arbitrary orthonormal
basis of this subspace therefore gives N²−1, not N², complex coordinates.
The number-density observable of the Gaussian computation is literally
the contraction Tr(Z†Z) in these coordinates. -/
noncomputable section
namespace AdS5CFT4.Protected.NumberPrimary
open Matrix MvPolynomial
open scoped Classical ComplexConjugate
abbrev HS (N:ℕ):=EuclideanSpace ℂ (Fin N×Fin N)
def asMat {N:ℕ} (v:HS N):Matrix (Fin N) (Fin N) ℂ:=fun i j=>v (i,j)
def traceL (N:ℕ):HS N→ₗ[ℂ] ℂ where
 toFun v:=∑i,v (i,i)
 map_add' v w:=by simp [Finset.sum_add_distrib]
 map_smul' c v:=by simp [Finset.mul_sum]
abbrev tracelessHS (N:ℕ):=LinearMap.ker (traceL N)
theorem trace_kernel {N:ℕ} (v:HS N):v∈tracelessHS N ↔ (asMat v).trace=0:=Iff.rfl
theorem dim_adjoint {N:ℕ} (hN:0<N):Module.finrank ℂ (tracelessHS N)=N^2-1:=by
 let s:Fin N:=⟨0,hN⟩
 have surj:Function.Surjective (traceL N):=by
   intro c;refine ⟨WithLp.toLp 2 (fun e:Fin N×Fin N=>if e=(s,s) then c else 0),?_⟩
   change (∑i:Fin N,if (i,i)=(s,s) then c else 0)=c
   simp
 have h:=(traceL N).finrank_range_add_finrank_ker
 have rankH:Module.finrank ℂ (HS N)=N*N:=by simp [HS]
 have rankR:Module.finrank ℂ (LinearMap.range (traceL N))=1:=by rw [LinearMap.range_eq_top.mpr surj];simp
 rw [rankH,rankR] at h
 change Module.finrank ℂ ↥(LinearMap.ker (traceL N))=_
 rw [sq];omega
abbrev adjointIndex (N:ℕ):=Fin (Module.finrank ℂ (tracelessHS N))
def adjointCoords {N:ℕ} (z:adjointIndex N→ℂ):tracelessHS N:=
 (stdOrthonormalBasis ℂ (tracelessHS N)).repr.symm (WithLp.toLp 2 z)
theorem physical_traceless {N:ℕ} (z:adjointIndex N→ℂ):(asMat (adjointCoords z).val).trace=0:=
 (trace_kernel _).mp (adjointCoords z).property
theorem density_as_norm {ι:Type*} [Fintype ι] (z:ι→ℂ):
 density z=(‖(WithLp.toLp 2 z:EuclideanSpace ℂ ι)‖^2:ℝ):=by
 rw [PiLp.norm_sq_eq_of_L2];push_cast
 unfold density
 apply Finset.sum_congr rfl;intro i _
 change conj (z i)*z i=(‖z i‖:ℂ)^2
 rw [mul_comm,Complex.mul_conj']
theorem trace_sq {N:ℕ} (v:HS N):
 ((asMat v).conjTranspose*asMat v).trace=(‖v‖^2:ℝ):=by
 rw [←density_as_norm (fun i=>v i)]
 unfold density
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
   asMat,Fintype.sum_prod_type]
 rw [Finset.sum_comm]
theorem physical_radial {N:ℕ} (z:adjointIndex N→ℂ):
 ((asMat (adjointCoords z).val).conjTranspose*asMat (adjointCoords z).val).trace=density z:=by
 rw [trace_sq,density_as_norm]
 have eq:‖(adjointCoords z).val‖=‖(WithLp.toLp 2 z:EuclideanSpace ℂ (adjointIndex N))‖:=
   (stdOrthonormalBasis ℂ (tracelessHS N)).repr.symm.norm_map _
 rw [eq]
/-- Every literal trace of powers of a matrix whose entries are linear forms
is homogeneous. This applies both to unconstrained indices and after the
trace-free orthonormal basis substitution. -/
theorem linear_trace {ι:Type*} [Fintype ι] {N:ℕ} (A:Matrix (Fin N) (Fin N) (P ι))
 (lin:∀ i j,(A i j).IsHomogeneous 1) (k:ℕ):(A^k).trace.IsHomogeneous k:=by
 have h:∀ n:ℕ,∀ i j,((A^n) i j).IsHomogeneous n:=by
   intro n;induction n with
   | zero=>intro i j;rw [pow_zero];change (if i=j then (1:P ι) else 0).IsHomogeneous 0;split
           · exact isHomogeneous_one _ _
           · exact isHomogeneous_zero _ _ _
   | succ n ih=>intro i j;rw [pow_succ,Matrix.mul_apply]
                exact IsHomogeneous.sum _ _ _ (fun l _=>(ih i l).mul (lin l j))
 exact IsHomogeneous.sum _ _ _ (fun i _=>h k i i)
def genericMat {N:ℕ}:Matrix (Fin N) (Fin N) (P (Fin N×Fin N)):=fun i j=>X (i,j)
def SUmat (N:ℕ):Matrix (Fin N) (Fin N) (P (adjointIndex N)):=fun i j=>
 ∑a:adjointIndex N,C (asMat ((stdOrthonormalBasis ℂ (tracelessHS N)) a).val i j)*X a
theorem SU_realized {N:ℕ} (z:adjointIndex N→ℂ):
 (eval z).mapMatrix (SUmat N)=asMat (adjointCoords z).val:=by
 ext i j
 simp only [RingHom.mapMatrix_apply,Matrix.map_apply,SUmat,map_sum,map_mul,eval_C,eval_X]
 have e:adjointCoords z=∑a:adjointIndex N,z a • (stdOrthonormalBasis ℂ (tracelessHS N)) a:=by
   rw [←(stdOrthonormalBasis ℂ (tracelessHS N)).sum_repr (adjointCoords z)]
   simp [adjointCoords]
 rw [e];simp [asMat,mul_comm]
theorem SU_trace_degree (N k:ℕ):((SUmat N)^k).trace.IsHomogeneous k:=
 linear_trace _ (fun _ _=>IsHomogeneous.sum _ _ _ (fun a _=>isHomogeneous_C_mul_X _ _)) k
theorem U_trace_degree (N k:ℕ):((genericMat (N:=N))^k).trace.IsHomogeneous k:=
 linear_trace _ (fun _ _=>isHomogeneous_X ℂ _) k
end AdS5CFT4.Protected.NumberPrimary
#print axioms AdS5CFT4.Protected.NumberPrimary.dim_adjoint
#print axioms AdS5CFT4.Protected.NumberPrimary.physical_radial
#print axioms AdS5CFT4.Protected.NumberPrimary.SU_realized
