import AdS5CFT4.SUSY.USp8Block
import AdS5CFT4.SUSY.USp8Primitive
/-! Genuine full (non-diagonal) dual-block action preserves the
actual symplectic trace. Consequently all primitive kernels used
as the 27/48/42 are invariant representations of the actual
block subgroup. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Matrix
lemma dual_pair_coeff(U V:Block)(h:Uᵀ*V=1)(j k:Fin 4):
 (∑i:Fin 4,V i k*U i j)=if j=k then 1 else 0:=by
 have E:=congrArg (fun B:Block=>B j k) h
 simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at E
 simpa [mul_comm] using E
theorem actual_block_contract(U V:Block)(h:Uᵀ*V=1)(x:E8):
 contract (blockExterior U V x)=blockExterior U V (contract x):=by
 unfold contract
 simp only [LinearMap.sum_apply,pairLower,Module.End.mul_apply]
 simp_rw [block_annih_p,block_annih_m]
 rw [←map_sum]
 congr 1
 simp only [map_sum,map_smul,smul_sum,smul_smul]
 calc
  _=∑k:Fin 4,∑j:Fin 4,(∑i:Fin 4,V i k*U i j) • annih (m k) (annih (p j) x):=by
   rw [sum_comm]
   apply sum_congr rfl;intro k _
   rw [sum_comm]
   simp_rw [sum_smul]
  _=∑k:Fin 4,∑j:Fin 4,(if j=k then (1:ℂ) else 0) • annih (m k) (annih (p j) x):=by
   simp_rw [dual_pair_coeff U V h]
  _=∑k:Fin 4,annih (m k) (annih (p k) x):=by
   apply sum_congr rfl;intro k _
   simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',mem_univ,if_true]
theorem block_grade(U V:Block)(n:ℕ)(x:E8)(hx:x∈Grade n):blockExterior U V x∈Grade n:=by
 have H:(Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ n (M:=U8))))=Grade n:=
  ExteriorAlgebra.ιMulti_span_fixedDegree ℂ n
 rw [←H] at hx
 induction hx using Submodule.span_induction with
 | mem x hx=>
   obtain ⟨v,rfl⟩:=hx
   change ExteriorAlgebra.map (blockMap U V) (ExteriorAlgebra.ιMulti ℂ n v)∈Grade n
   rw [ExteriorAlgebra.map_apply_ιMulti]
   exact multi_grade _ _
 | zero=>simp
 | add x y hx hy hx' hy'=>rw [map_add];exact (Grade n).add_mem hx' hy'
 | smul c x hx hx'=>rw [map_smul];exact (Grade n).smul_mem c hx'
def blockGrade(U V:Block)(n:ℕ):Module.End ℂ (Grade n):=
 (blockExterior U V).toLinearMap.restrict (fun x hx=>block_grade U V n x hx)
theorem block_trace(U V:Block)(h:Uᵀ*V=1)(k:ℕ)(x:Grade (k+2)):
 traceMap k (blockGrade U V (k+2) x)=blockGrade U V k (traceMap k x):=by
 apply Subtype.ext
 exact actual_block_contract U V h x
theorem block_primitive(U V:Block)(h:Uᵀ*V=1)(k:ℕ)(x:Grade (k+2))(hx:x∈primitive k):
 blockGrade U V (k+2) x∈primitive k:=by
 change traceMap k x=0 at hx
 change traceMap k (blockGrade U V (k+2) x)=0
 rw [block_trace U V h k,hx,map_zero]
#print axioms actual_block_contract
#print axioms block_primitive
end AdS5CFT4.SUSY.USp8
