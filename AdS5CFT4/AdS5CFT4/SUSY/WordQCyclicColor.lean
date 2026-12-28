import AdS5CFT4.SUSY.WordQCyclicQuotient
/-! Actual relabeling of the colour tensor, simultaneous with a
letter permutation operator. The cyclic relation and cohomology
statements are derived from literal tensor maps. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open scoped TensorProduct

def colorWordPerm{n N:ℕ}(π:Equiv.Perm (Fin n)):Module.End ℂ (ColorWord n N):=
 (PiTensorProduct.reindex ℂ (fun _:Fin n=>↥(adjointColor N)) π).toLinearMap
lemma actual_colorWordPerm{n N:ℕ}(π:Equiv.Perm (Fin n))(v:Fin n→↥(adjointColor N)):
 colorWordPerm π (PiTensorProduct.tprod ℂ v)=PiTensorProduct.tprod ℂ (v ∘ π.symm):=by
 simp [colorWordPerm,PiTensorProduct.reindex_tprod,Function.comp_def]
theorem colorWordPerm_gauge_comm{n N:ℕ}(π:Equiv.Perm (Fin n))(g:Units (ColorMat N)):
 colorWordPerm π*colorWordGauge g=colorWordGauge g*colorWordPerm π:=by
 exact (PiTensorProduct.map_comp_reindex_eq (fun _:Fin n=>colorConj g) π).symm

def colorLetterPerm{n N:ℕ}(π:Equiv.Perm (Fin n))(A:WOp n):WCOp n N:=
 TensorProduct.map A (colorWordPerm π)
lemma colorLetterPerm_read{n N:ℕ}(π:Equiv.Perm (Fin n))(A:WOp n)
 (v:WordFock n)(c:ColorWord n N):
 colorLetterPerm π A (v ⊗ₜ[ℂ] c)=A v ⊗ₜ[ℂ] colorWordPerm π c:=by
 simp [colorLetterPerm]
lemma colorLetterPerm_comm{n N:ℕ}(π:Equiv.Perm (Fin n))(A B:WOp n)(h:B*A=A*B):
 wordLift N B*colorLetterPerm π A=colorLetterPerm π A*wordLift N B:=by
 apply TensorProduct.ext';intro v c
 simp only [Module.End.mul_apply,wordLift_read,colorLetterPerm_read]
 have E:=LinearMap.congr_fun h v
 change B (A v)=A (B v) at E
 rw [E]
theorem colorLetterPerm_gauge_comm{n N:ℕ}(π:Equiv.Perm (Fin n))(A:WOp n)(g:Units (ColorMat N)):
 coloredGauge g*colorLetterPerm π A=colorLetterPerm π A*coloredGauge g:=by
 apply TensorProduct.ext';intro v c
 simp only [Module.End.mul_apply,coloredGauge_read,colorLetterPerm_read]
 have E:=LinearMap.congr_fun (colorWordPerm_gauge_comm π g) c
 change colorWordPerm π (colorWordGauge g c)=colorWordGauge g (colorWordPerm π c) at E
 rw [E]
theorem colorLetterPerm_preserve_physical{n N:ℕ}(π:Equiv.Perm (Fin n))(A:WOp n)
 (hc:∀j:Fin n,wordCentral j*A=A*wordCentral (π.symm j))
 (G:Set (Units (ColorMat N)))(v:ColoredWord n N)(hv:wordGaugePhysical G v):
 wordGaugePhysical G (colorLetterPerm π A v):=by
 constructor
 · intro j
   have e:wordLift N (wordCentral j)*colorLetterPerm π A=
       colorLetterPerm π A*wordLift N (wordCentral (π.symm j)):=by
    apply TensorProduct.ext';intro u c
    simp only [Module.End.mul_apply,wordLift_read,colorLetterPerm_read]
    exact congrArg (fun x=>x ⊗ₜ[ℂ] colorWordPerm π c) (LinearMap.congr_fun (hc j) u)
   have E:=LinearMap.congr_fun e v
   change wordLift N (wordCentral j) (colorLetterPerm π A v)=
     colorLetterPerm π A (wordLift N (wordCentral (π.symm j)) v) at E
   rw [hv.1 _,map_zero] at E
   exact E
 · intro g hg
   have E:=LinearMap.congr_fun (colorLetterPerm_gauge_comm π A g) v
   change coloredGauge g (colorLetterPerm π A v)=colorLetterPerm π A (coloredGauge g v) at E
   rw [hv.2 g hg] at E;exact E

theorem actual_cyclic_color_harmonic{n N:ℕ}(π:Equiv.Perm (Fin n))(A:WOp n)
 (hS:A*wordS n=wordS n*A)(hH:A*wordH n=wordH n*A)
 (v:ColoredWord n N)
 (hv:wordLift N (wordQ n) v∈wordCyclicRel (colorLetterPerm π A)):
 wordLift N (wordH n) (wordLift N (wordProj n) v)=0 ∧
 wordLift N (wordQ n) (wordLift N (wordProj n) v)=0 ∧
 v-wordLift N (wordProj n) v-
 wordLift N (wordQ n) (wordLift N (wordS n) (wordLift N (wordInv n) v))∈
 wordCyclicRel (colorLetterPerm π A):=by
 exact word_cyclic_closed_harmonic _ (colorLetterPerm_comm π A _ hS.symm)
    (colorLetterPerm_comm π A _ (wordDiag_comm _ _ hH).symm) v hv
#print axioms colorWordPerm_gauge_comm
#print axioms colorLetterPerm_preserve_physical
#print axioms actual_cyclic_color_harmonic
end AdS5CFT4.SUSY.Singleton.IndexDifferential
