import AdS5CFT4.SUSY.USp8Torus
/-! Actual 4⊕4* block embedding, not merely its diagonal weights.
The second block is constrained by UᵀV=I, exactly the algebraic
dual representation. These are complexified symplectic transforms;
for compact SU4 use the supplied unitary determinant-one block. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Matrix
abbrev Block:=Matrix (Fin 4) (Fin 4) ℂ
def blockFun(U V:Block)(x:U8)(i:I8):ℂ:=
 Fin.addCases (motive:=fun _=>ℂ) (fun j=>∑k:Fin 4,U j k*x (p k)) (fun j=>∑k:Fin 4,V j k*x (m k)) i
lemma block_p(U V:Block)(x:U8)(j:Fin 4):blockFun U V x (p j)=∑k:Fin 4,U j k*x (p k):=by
 simp only [blockFun,p,Fin.addCases_left]
lemma block_m(U V:Block)(x:U8)(j:Fin 4):blockFun U V x (m j)=∑k:Fin 4,V j k*x (m k):=by
 simp only [blockFun,m,Fin.addCases_right]
def blockMap(U V:Block):U8→ₗ[ℂ] U8 where
 toFun:=blockFun U V
 map_add' x y:=by
  funext j
  refine Fin.addCases (m:=4) (n:=4) (motive:=fun i=>blockFun U V (x+y) i=(blockFun U V x+blockFun U V y) i) ?_ ?_ j
  · intro i
    change blockFun U V (x+y) (p i)=blockFun U V x (p i)+blockFun U V y (p i)
    simp [block_p,Pi.add_apply,mul_add,sum_add_distrib]
  · intro i
    change blockFun U V (x+y) (m i)=blockFun U V x (m i)+blockFun U V y (m i)
    simp [block_m,Pi.add_apply,mul_add,sum_add_distrib]
 map_smul' c x:=by
  funext j
  refine Fin.addCases (m:=4) (n:=4) (motive:=fun i=>blockFun U V (c•x) i=(c•blockFun U V x) i) ?_ ?_ j
  · intro i
    change blockFun U V (c•x) (p i)=c*blockFun U V x (p i)
    simp only [block_p,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl;intro k _;ring
  · intro i
    change blockFun U V (c•x) (m i)=c*blockFun U V x (m i)
    simp only [block_m,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl;intro k _;ring
theorem pull_p(U V:Block)(i:Fin 4):
 (vDual (p i)).comp (blockMap U V)=∑j:Fin 4,U i j • vDual (p j):=by
 apply LinearMap.ext;intro x
 change blockFun U V x (p i)=_
 rw [block_p]
 simp [LinearMap.sum_apply,vDual,smul_eq_mul]
theorem pull_m(U V:Block)(i:Fin 4):
 (vDual (m i)).comp (blockMap U V)=∑j:Fin 4,V i j • vDual (m j):=by
 apply LinearMap.ext;intro x
 change blockFun U V x (m i)=_
 rw [block_m]
 simp [LinearMap.sum_apply,vDual,smul_eq_mul]
def blockExterior(U V:Block):E8→ₐ[ℂ] E8:=ExteriorAlgebra.map (blockMap U V)
theorem block_annih_p(U V:Block)(i:Fin 4)(x:E8):
 annih (p i) (blockExterior U V x)=
 blockExterior U V (∑j:Fin 4,U i j • annih (p j) x):=by
 change CliffordAlgebra.contractLeft _ (ExteriorAlgebra.map _ x)=_
 rw [dual_natural,pull_p,map_sum]
 simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,annih,blockExterior]
theorem block_annih_m(U V:Block)(i:Fin 4)(x:E8):
 annih (m i) (blockExterior U V x)=
 blockExterior U V (∑j:Fin 4,V i j • annih (m j) x):=by
 change CliffordAlgebra.contractLeft _ (ExteriorAlgebra.map _ x)=_
 rw [dual_natural,pull_m,map_sum]
 simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,annih,blockExterior]
#print axioms block_annih_p
#print axioms block_annih_m
end AdS5CFT4.SUSY.USp8
