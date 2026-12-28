import AdS5CFT4.SUSY.USp8BlockInvariant
import AdS5CFT4.SUSY.USp8SU4Content
/-! Actual original SU4 matrix group (already used for the
physical N=4 R fundamental) embedded into the 4⊕bar4 dual block
of the symplectic exterior tensors. The arbitrary nonzero t
extends the paired compact phase to the complex torus. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Matrix
open AdS5CFT4.SUSY (RGroup)
def compactPlus(t:ℂ)(U:RGroup):Block:=t • (U:Block)
def compactMinus(t:ℂ)(U:RGroup):Block:=t⁻¹ • (U:Block).map star
lemma unitary_dual(U:RGroup):(U:Block)ᵀ*(U:Block).map star=1:=by
 have H:=Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
 have E:=congrArg Matrix.transpose H
 simpa [Matrix.transpose_mul,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_transpose] using E
theorem compact_dual_pair(t:ℂ)(ht:t≠0)(U:RGroup):
 (compactPlus t U)ᵀ*compactMinus t U=1:=by
 unfold compactPlus compactMinus
 rw [Matrix.transpose_smul,smul_mul_assoc,mul_smul_comm,unitary_dual,smul_smul,mul_inv_cancel₀ ht,one_smul]
theorem compact_R_preserves(t:ℂ)(ht:t≠0)(U:RGroup)(k:ℕ)(x:Grade (k+2))(hx:x∈primitive k):
 blockGrade (compactPlus t U) (compactMinus t U) (k+2) x∈primitive k:=
 block_primitive _ _ (compact_dual_pair t ht U) k x hx
theorem actual_block_diagonal(t:ℂ)(b:Fin 4→ℂ):
 blockMap (Matrix.diagonal (fun i=>t*b i)) (Matrix.diagonal (fun i=>t⁻¹*(b i)⁻¹))=scale (paired t b):=by
 apply LinearMap.ext;intro x
 funext j
 refine Fin.addCases (m:=4) (n:=4) (motive:=fun i=>blockMap _ _ x i=scale _ x i) ?_ ?_ j
 · intro i
   change blockFun _ _ x (p i)=paired t b (p i)*x (p i)
   simp [block_p,paired_p,Matrix.diagonal_apply]
 · intro i
   change blockFun _ _ x (m i)=paired t b (m i)*x (m i)
   simp [block_m,paired_m,Matrix.diagonal_apply]
theorem actual_diagonal_exterior(t:ℂ)(b:Fin 4→ℂ):
 blockExterior (Matrix.diagonal (fun i=>t*b i)) (Matrix.diagonal (fun i=>t⁻¹*(b i)⁻¹))=torus (paired t b):=by
 unfold blockExterior torus
 rw [actual_block_diagonal]
#print axioms compact_R_preserves
#print axioms actual_diagonal_exterior
end AdS5CFT4.SUSY.USp8
