import AdS5CFT4.Localization.SurfaceWishartRestriction
import AdS5CFT4.Localization.SurfaceWishartLimit
import AdS5CFT4.Localization.SurfaceCPOCycle
import Mathlib.LinearAlgebra.Matrix.Reindex
/-! The original two-Levi off-block Hermitian scalar at zero diagonal
residue is literally σ times the rectangular Hermitian block. The
actual Gaussian marginal then makes every even trace a measured
Wishart trace, including the imaginary physical σ and all colors. -/
noncomputable section
open Matrix MeasureTheory Finset Filter
open scoped Classical ComplexConjugate Topology
namespace AdS5CFT4.Localization.SurfaceWishart
open AdS5CFT4.Protected.Gaussian

def blocks(m n:ℕ)(i:Fin (m+n)):Bool:=decide (i.val<m)
def Hmat{m n:ℕ}(z:State m n):Matrix (Fin m⊕Fin n) (Fin m⊕Fin n) ℂ:=fromBlocks 0 (X z) (X z)ᴴ 0
def reidx(m n:ℕ):Matrix (Fin (m+n)) (Fin (m+n)) ℂ ≃ₐ[ℂ] Matrix (Fin m⊕Fin n) (Fin m⊕Fin n) ℂ:=
  Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv.symm

lemma block_left(m n:ℕ)(i:Fin m):blocks m n (Fin.castAdd n i)=true:=by simp [blocks,i.isLt]
lemma block_right(m n:ℕ)(i:Fin n):blocks m n (Fin.natAdd m i)=false:=by simp [blocks]
lemma color_lt(m n:ℕ)(i:Fin m)(j:Fin n):Fin.castAdd n i<Fin.natAdd m j:=by
  change i.val<m+j.val
  omega
lemma reindex_physical{m n:ℕ}(z:SurfaceCPO.State (Fin (m+n)))(σ:ℂ):
    reidx m n (SurfaceCPO.fluctMatrix (blocks m n) σ z)=σ • Hmat (restriction z):=by
  ext (i | i) (j | j)
  · change SurfaceCPO.fluct (blocks m n) σ z (Fin.castAdd n i) (Fin.castAdd n j)=_
    simp [SurfaceCPO.fluct,block_left,Hmat]
  · change SurfaceCPO.fluct (blocks m n) σ z (Fin.castAdd n i) (Fin.natAdd m j)=_
    simp [SurfaceCPO.fluct,block_left,block_right,SurfaceCPO.raw,SurfaceCPO.upper,SurfaceCPO.key,color_lt,Hmat,X,restriction,embedded]
    left;rfl
  · change SurfaceCPO.fluct (blocks m n) σ z (Fin.natAdd m i) (Fin.castAdd n j)=_
    have A:=color_lt m n j i
    simp [SurfaceCPO.fluct,block_left,block_right,SurfaceCPO.raw,SurfaceCPO.upper,SurfaceCPO.key,A.not_gt,Hmat,X,restriction,embedded]
    left;rfl
  · change SurfaceCPO.fluct (blocks m n) σ z (Fin.natAdd m i) (Fin.natAdd m j)=_
    simp [SurfaceCPO.fluct,block_right,Hmat]
lemma trace_reidx{m n:ℕ}(M:Matrix (Fin (m+n)) (Fin (m+n)) ℂ):
    Matrix.trace (reidx m n M)=Matrix.trace M:=by
  change (∑i:Fin m⊕Fin n,M (finSumFinEquiv i) (finSumFinEquiv i))=∑i:Fin (m+n),M i i
  exact Equiv.sum_comp finSumFinEquiv (fun j:Fin (m+n)↦M j j)
lemma trace_even{m n k:ℕ}(K:0<k)(z:State m n):
    Matrix.trace ((Hmat z)^(2*k))=2*Matrix.trace ((A z)^k):=by
  rw [pow_mul,Hmat,pow_two,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_mul,mul_zero,zero_add,add_zero]
  rw [fromBlocks_diagonal_pow]
  unfold Matrix.trace
  rw [Fintype.sum_sum_type]
  change Matrix.trace ((X z*(X z)ᴴ)^k)+Matrix.trace (((X z)ᴴ*X z)^k)=2*Matrix.trace ((A z)^k)
  rw [←Matrix.trace_mul_pow_comm_of_ne_zero (X z) (X z)ᴴ K.ne']
  unfold A
  ring
theorem exact_block{m n k:ℕ}(K:0<k)(z:SurfaceCPO.State (Fin (m+n)))(σ:ℂ):
    Matrix.trace ((SurfaceCPO.fluctMatrix (blocks m n) σ z)^(2*k))=
      2*σ^(2*k)*Matrix.trace ((A (restriction z))^k):=by
  rw [←trace_reidx,map_pow,reindex_physical,smul_pow,Matrix.trace_smul,trace_even K,smul_eq_mul]
  ring
def surfaceMoment(m n k:ℕ)(σ:ℂ):ℂ:=
  ∫z:SurfaceCPO.State (Fin (m+n)),Matrix.trace ((SurfaceCPO.fluctMatrix (blocks m n) σ z)^(2*k))
      ∂ensemble (SurfaceCPO.Edge (Fin (m+n)))
theorem actual_surface{m n k:ℕ}(K:0<k)(σ:ℂ):
    surfaceMoment m n k σ=2*σ^(2*k)*moment m n k:=by
  unfold surfaceMoment
  simp_rw [exact_block K]
  rw [integral_const_mul,originalTrace_moment K]

theorem original_even_moment{m n k:ℕ}(K:0<k)(σ:ℂ):
    surfaceMoment m n k σ=2*σ^(2*k)*∑p:Equiv.Perm (Fin k),(m:ℂ)^AdS5CFT4.Protected.ColorLoops.cycles (rowPerm k p)*(n:ℂ)^AdS5CFT4.Protected.ColorLoops.cycles p:=by
  rw [actual_surface K,finite_exact K]
#print axioms exact_block
#print axioms original_even_moment
end AdS5CFT4.Localization.SurfaceWishart
