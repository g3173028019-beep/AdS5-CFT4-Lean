import AdS5CFT4.SUSY.USp8Torus
import Mathlib.LinearAlgebra.Trace
/-! Actual character of the homogeneous exterior action. Each
basis vector is the exterior product of a unique occupation subset,
and its eigenvalue is the actual product of the respective eight
diagonal fundamental weights. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Set Set.powersetCard Matrix
def gBasis(n:ℕ):Module.Basis (powersetCard I8 n) ℂ (Grade n):=
 (Pi.basisFun ℂ I8).exteriorPower n
def gWeight(a:I8→ℂ){n:ℕ}(s:powersetCard I8 n):ℂ:=∏i∈s.val,a i
theorem actual_torus_basis(a:I8→ℂ)(n:ℕ)(s:powersetCard I8 n):
 torusGrade a n (gBasis n s)=gWeight a s • gBasis n s:=by
 apply Subtype.ext
 let e:Fin n ↪o I8:=ofFinEmbEquiv.symm s
 have E:Finset.univ.map e.toEmbedding=s.val:=by
  ext i;rw [Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨j,rfl⟩
  · intro H
    obtain ⟨j,hj⟩:i∈Set.range e:=(mem_range_ofFinEmbEquiv_symm_iff_mem s _).mpr H
    exact ⟨j,mem_univ _,hj⟩
 have W:(∏j:Fin n,a (e j))=gWeight a s:=by
  calc _=∏i∈Finset.univ.map e.toEmbedding,a i:=by rw [Finset.prod_map];rfl
       _=gWeight a s:=congrArg (fun S:Finset I8=>∏i∈S,a i) E
 have F:(gBasis n s:E8)=ExteriorAlgebra.ιMulti ℂ n (fun j=>vBasis (e j)):=by
  unfold gBasis
  rw [←ExteriorAlgebra.basis_eq_coe_basis]
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  unfold ExteriorAlgebra.ιMulti_family
  congr 1
  funext j
  simp [e,vBasis,Pi.basisFun_apply]
 change torus a (gBasis n s:E8)=gWeight a s • (gBasis n s:E8)
 rw [F]
 unfold torus
 rw [ExteriorAlgebra.map_apply_ιMulti]
 change ExteriorAlgebra.ιMulti ℂ n (fun j=>scale a (vBasis (e j)))=_
 simp_rw [scale_basis]
 change (ExteriorAlgebra.ιMulti ℂ n (M:=U8)).toMultilinearMap
   (fun j=>a (e j) • vBasis (e j))=_
 rw [(ExteriorAlgebra.ιMulti ℂ n (M:=U8)).toMultilinearMap.map_smul_univ]
 simp only [RingHom.id_apply]
 rw [W]
 rfl
theorem graded_character(a:I8→ℂ)(n:ℕ):
 LinearMap.trace ℂ (Grade n) (torusGrade a n)=∑s:powersetCard I8 n,gWeight a s:=by
 rw [LinearMap.trace_eq_matrix_trace ℂ (gBasis n)]
 unfold Matrix.trace Matrix.diag
 apply sum_congr rfl;intro s _
 rw [LinearMap.toMatrix_apply, actual_torus_basis]
 simp [Module.Basis.repr_self]
#print axioms actual_torus_basis
#print axioms graded_character
end AdS5CFT4.SUSY.USp8
