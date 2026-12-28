import AdS5CFT4.SUSY.MassiveSpinCovariance
import AdS5CFT4.SUSY.RMultiplet
/-! The actual exterior action of the two spin doublets in the
positive half-BPS modes. Here Fin 4 enumerates (block,spin), not
the R fundamental of the massless singleton. The same algebraic
exterior machinery is reused; its weights are recomputed for the
physical rest little group SU(2). -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open AdS5CFT4.SUSY
open Matrix Finset Set Set.powersetCard
open scoped Matrix
def spinBlock(U:Matrix Two Two ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
 !![U 0 0,U 0 1,0,0; U 1 0,U 1 1,0,0;
    0,0,U 0 0,U 0 1; 0,0,U 1 0,U 1 1]
theorem spinBlock_mul(U W:Matrix Two Two ℂ):spinBlock (U*W)=spinBlock U*spinBlock W:=by
 ext i j;fin_cases i <;>fin_cases j <;>
  simp [spinBlock,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_four]
def spinExterior(U:Matrix Two Two ℂ):Multiplet→ₐ[ℂ] Multiplet:=
 flavorMap (spinBlock U).mulVecLin
theorem spinExterior_mul(U W:Matrix Two Two ℂ)(ψ:Multiplet):
 spinExterior (U*W) ψ=spinExterior U (spinExterior W ψ):=by
 unfold spinExterior flavorMap
 have H:(spinBlock (U*W)).mulVecLin=(spinBlock U).mulVecLin.comp (spinBlock W).mulVecLin:=by
  apply LinearMap.ext;intro v
  rw [spinBlock_mul]
  exact (Matrix.mulVec_mulVec v _ _).symm
 rw [H,←ExteriorAlgebra.map_comp_map]
 rfl
def spinWeight(i:Fin 4):ℤ:=if i=0∨i=2 then 1 else -1
def occupationWeight(s:Finset (Fin 4)):ℤ:=∑i∈s,spinWeight i
def torus2(t:ℂ):Matrix Two Two ℂ:=!![t,0;0,t⁻¹]
lemma torus_block(t:ℂ):spinBlock (torus2 t)=Matrix.diagonal (fun i=>t^(spinWeight i)):=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [spinBlock,torus2,spinWeight,Matrix.diagonal_apply,zpow_neg_one]
lemma torus_vector(t:ℂ)(i:Fin 4):
 (spinBlock (torus2 t)).mulVecLin (rBasis i)= t^(spinWeight i) • rBasis i:=by
 rw [torus_block]
 ext j
 by_cases H:j=i
 · subst j;simp [rBasis,Matrix.mulVec_diagonal]
 · simp [rBasis,Matrix.mulVec_diagonal,H,Ne.symm H]
theorem actual_spin_torus(t:ℂ)(ht:t≠0)(s:Finset (Fin 4)):
 spinExterior (torus2 t) (oneParticleBasis s)=t^(occupationWeight s) • oneParticleBasis s:=by
 let P:Set.powersetCard (Fin 4) s.card:=(prodEquiv.symm s).2
 let e:Fin s.card ↪o Fin 4:=ofFinEmbEquiv.symm P
 have E:Finset.univ.map e.toEmbedding=s:=by
  ext i;rw [Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem P _).mp ⟨j,rfl⟩
  · intro H
    obtain ⟨j,hj⟩:i∈Set.range e:=(mem_range_ofFinEmbEquiv_symm_iff_mem P _).mpr H
    exact ⟨j,mem_univ _,hj⟩
 have W:(∑j:Fin s.card,spinWeight (e j))=occupationWeight s:=by
  calc _=∑i∈Finset.univ.map e.toEmbedding,spinWeight i:=by rw [Finset.sum_map];rfl
       _=occupationWeight s:=congrArg (fun F:Finset (Fin 4)=>∑i∈F,spinWeight i) E
 have Pow(s':Finset (Fin s.card)):(∏j∈s',t^(spinWeight (e j)))=t^(∑j∈s',spinWeight (e j)):=by
  induction s' using Finset.induction_on with
  | empty=>simp
  | insert a s' ha ih=>rw [prod_insert ha,sum_insert ha,ih,zpow_add₀ ht]
 unfold spinExterior flavorMap oneParticleBasis
 rw [ExteriorAlgebra.basis_apply]
 have H:ExteriorAlgebra.ιMulti_family ℂ s.card (Pi.basisFun ℂ (Fin 4)) P=
   ExteriorAlgebra.ιMulti ℂ s.card (fun j=>rBasis (e j)):=by
  unfold ExteriorAlgebra.ιMulti_family
  congr 1
  funext j
  simp [e,rBasis,Pi.basisFun_apply]
 change ExteriorAlgebra.map (spinBlock (torus2 t)).mulVecLin
   (ExteriorAlgebra.ιMulti_family ℂ s.card (Pi.basisFun ℂ (Fin 4)) P)=
   t^(occupationWeight s) • ExteriorAlgebra.ιMulti_family ℂ s.card (Pi.basisFun ℂ (Fin 4)) P
 rw [H]
 rw [ExteriorAlgebra.map_apply_ιMulti]
 change ExteriorAlgebra.ιMulti ℂ s.card (fun j=>(spinBlock (torus2 t)).mulVecLin (rBasis (e j)))=_
 simp_rw [torus_vector]
 change (ExteriorAlgebra.ιMulti ℂ s.card (M:=RVector)).toMultilinearMap
    (fun j=>t^(spinWeight (e j)) • rBasis (e j))=_
 rw [(ExteriorAlgebra.ιMulti ℂ s.card (M:=RVector)).toMultilinearMap.map_smul_univ]
 simp only [RingHom.id_apply]
 rw [Pow Finset.univ,W]
 rfl
#print axioms spinBlock_mul
#print axioms spinExterior_mul
#print axioms actual_spin_torus
end AdS5CFT4.SUSY.MassiveRest
