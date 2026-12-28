import AdS5CFT4.SUSY.WordQHomotopy
import AdS5CFT4.SUSY.DoubleQColor
/-! Actual arbitrary finite colour tensor attached to the
literal arbitrary-length singleton words. The gauge action
conjugates every traceless matrix independently, in the same
finite SU(N) convention as the verified two-letter sector.
No assumption about interacting words or Haar integrals. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open scoped TensorProduct
open Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev ColorWord(n N:ℕ):=⨂[ℂ] (_:Fin n),↥(adjointColor N)
instance colorWordAddGroup(n N:ℕ):AddCommGroup (ColorWord n N):=Module.addCommMonoidToAddCommGroup ℂ
abbrev ColoredWord(n N:ℕ):=WordFock n ⊗[ℂ] ColorWord n N
abbrev WCOp(n N:ℕ):=Module.End ℂ (ColoredWord n N)

def colorWordGauge{n N:ℕ}(g:Units (ColorMat N)):Module.End ℂ (ColorWord n N):=
 PiTensorProduct.map (fun _:Fin n=>colorConj g)
lemma actual_colorWordGauge{n N:ℕ}(g:Units (ColorMat N))(x:Fin n→↥(adjointColor N)):
 colorWordGauge g (PiTensorProduct.tprod ℂ x)=PiTensorProduct.tprod ℂ (fun i=>colorConj g (x i)):=by
 simp [colorWordGauge]
def wordLift{n:ℕ}(N:ℕ)(A:WOp n):WCOp n N:=TensorProduct.map A LinearMap.id
def coloredGauge{n N:ℕ}(g:Units (ColorMat N)):WCOp n N:=TensorProduct.map LinearMap.id (colorWordGauge g)
lemma wordLift_read{n:ℕ}(N:ℕ)(A:WOp n)(v:WordFock n)(w:ColorWord n N):
 wordLift N A (v ⊗ₜ[ℂ] w)=A v ⊗ₜ[ℂ] w:=by simp [wordLift]
lemma coloredGauge_read{n N:ℕ}(g:Units (ColorMat N))(v:WordFock n)(w:ColorWord n N):
 coloredGauge g (v ⊗ₜ[ℂ] w)=v ⊗ₜ[ℂ] colorWordGauge g w:=by simp [coloredGauge]
theorem wordLift_comp{n:ℕ}(N:ℕ)(A B:WOp n):wordLift N (A*B)=wordLift N A*wordLift N B:=by
 apply TensorProduct.ext';intro v w;simp only [wordLift_read,Module.End.mul_apply]
theorem wordLift_add{n:ℕ}(N:ℕ)(A B:WOp n):wordLift N (A+B)=wordLift N A+wordLift N B:=by
 apply TensorProduct.ext';intro v w;simp only [wordLift_read,LinearMap.add_apply,TensorProduct.add_tmul]
theorem wordLift_sub{n:ℕ}(N:ℕ)(A B:WOp n):wordLift N (A-B)=wordLift N A-wordLift N B:=by
 apply TensorProduct.ext';intro v w;simp only [wordLift_read,LinearMap.sub_apply,TensorProduct.sub_tmul]
theorem wordLift_one(n N:ℕ):wordLift N (1:WOp n)=1:=by
 apply TensorProduct.ext';intro v w;simp [wordLift_read]
theorem wordLift_zero(n N:ℕ):wordLift N (0:WOp n)=0:=by
 apply TensorProduct.ext';intro v w;simp [wordLift_read]
theorem coloredGauge_comm{n N:ℕ}(g:Units (ColorMat N))(A:WOp n):
 coloredGauge g*wordLift N A=wordLift N A*coloredGauge g:=by
 apply TensorProduct.ext';intro v w;simp only [Module.End.mul_apply,wordLift_read,coloredGauge_read]
theorem wordLift_comm{n:ℕ}(N:ℕ)(A B:WOp n)(h:A*B=B*A):
 wordLift N A*wordLift N B=wordLift N B*wordLift N A:=by rw [←wordLift_comp,←wordLift_comp,h]

lemma word_homotopy_all(n:ℕ): (1:WOp n)=wordProj n+wordQ n*wordS n*wordInv n+wordS n*wordInv n*wordQ n:=by
 apply LinearMap.ext;intro v
 change v=wordProj n v+wordQ n (wordS n (wordInv n v))+ wordS n (wordInv n (wordQ n v))
 have H:wordQ n*wordInv n=wordInv n*wordQ n:=wordDiag_comm _ _ (wordQ_h n)
 have T:=LinearMap.congr_fun H v
 change wordQ n (wordInv n v)=wordInv n (wordQ n v) at T
 rw [←T]
 have E:=LinearMap.congr_fun (actual_word_anticomm n) (wordInv n v)
 change wordQ n (wordS n (wordInv n v))+wordS n (wordQ n (wordInv n v))=wordH n (wordInv n v) at E
 rw [word_inv_identity] at E
 rw [add_assoc,E];abel
theorem colored_homotopy_all(n N:ℕ):(1:WCOp n N)=wordLift N (wordProj n)+
 wordLift N (wordQ n)*wordLift N (wordS n)*wordLift N (wordInv n)+
 wordLift N (wordS n)*wordLift N (wordInv n)*wordLift N (wordQ n):=by
 rw [←wordLift_one n N,word_homotopy_all n,wordLift_add,wordLift_add]
 simp only [wordLift_comp]
theorem colored_proj_exact_zero{n N:ℕ}(v:ColoredWord n N):
 wordLift N (wordProj n) (wordLift N (wordQ n) v)=0:=by
 have Z:wordProj n*wordQ n=0:=by
  apply LinearMap.ext;intro u;exact wordProj_zero_exact u
 have H:wordLift N (wordProj n)*wordLift N (wordQ n)=0:=by
  rw [←wordLift_comp,Z,wordLift_zero]
 exact LinearMap.congr_fun H v
theorem colored_proj_h_zero{n N:ℕ}(v:ColoredWord n N):
 wordLift N (wordH n) (wordLift N (wordProj n) v)=0:=by
 have Z:wordH n*wordProj n=0:=by
  apply LinearMap.ext;intro u;exact wordProj_h_zero u
 have H:wordLift N (wordH n)*wordLift N (wordProj n)=0:=by
  rw [←wordLift_comp,Z,wordLift_zero]
 exact LinearMap.congr_fun H v
theorem colored_proj_q_zero{n N:ℕ}(v:ColoredWord n N):
 wordLift N (wordQ n) (wordLift N (wordProj n) v)=0:=by
 have Z:wordQ n*wordProj n=0:=by
  apply LinearMap.ext;intro u;exact wordProj_q_zero u
 have H:wordLift N (wordQ n)*wordLift N (wordProj n)=0:=by
  rw [←wordLift_comp,Z,wordLift_zero]
 exact LinearMap.congr_fun H v
theorem colored_closed_decomp{n N:ℕ}(v:ColoredWord n N)(hq:wordLift N (wordQ n) v=0):
 v=wordLift N (wordProj n) v+
 wordLift N (wordQ n) (wordLift N (wordS n) (wordLift N (wordInv n) v)):=by
 have E:=LinearMap.congr_fun (colored_homotopy_all n N) v
 change v=wordLift N (wordProj n) v+
   wordLift N (wordQ n) (wordLift N (wordS n) (wordLift N (wordInv n) v))+
   wordLift N (wordS n) (wordLift N (wordInv n) (wordLift N (wordQ n) v)) at E
 rw [hq,map_zero,map_zero,add_zero] at E
 exact E
theorem colored_proj_harmonic{n N:ℕ}(v:ColoredWord n N)(h:wordLift N (wordH n) v=0):
 wordLift N (wordProj n) v=v:=by
 have Z:wordH n*wordInv n=1-wordProj n:=by
  apply LinearMap.ext;intro u;exact word_inv_identity u
 have E:wordLift N (wordH n)*wordLift N (wordInv n)=1-wordLift N (wordProj n):=by
  rw [←wordLift_comp,Z,wordLift_sub,wordLift_one]
 have H:wordH n*wordInv n=wordInv n*wordH n:=wordDiag_comm _ _ rfl
 rw [wordLift_comm N _ _ H] at E
 have C:=LinearMap.congr_fun E v
 change wordLift N (wordInv n) (wordLift N (wordH n) v)=v-wordLift N (wordProj n) v at C
 rw [h,map_zero] at C
 exact (sub_eq_zero.mp C.symm).symm

def wordGaugePhysical{n N:ℕ}(G:Set (Units (ColorMat N)))(v:ColoredWord n N):Prop:=
 (∀j:Fin n,wordLift N (wordCentral j) v=0)∧∀g∈G,coloredGauge g v=v
theorem wordGauge_preserve{n N:ℕ}(G:Set (Units (ColorMat N)))(A:WOp n)
 (comm:∀j:Fin n,wordCentral j*A=A*wordCentral j)(v:ColoredWord n N)(h:wordGaugePhysical G v):
 wordGaugePhysical G (wordLift N A v):=by
 constructor
 · intro j
   have E:=LinearMap.congr_fun (wordLift_comm N _ _ (comm j)) v
   change wordLift N (wordCentral j) (wordLift N A v)=wordLift N A (wordLift N (wordCentral j) v) at E
   rw [h.1 j,map_zero] at E;exact E
 · intro g hg
   have E:=LinearMap.congr_fun (coloredGauge_comm g A) v
   change coloredGauge g (wordLift N A v)=wordLift N A (coloredGauge g v) at E
   rw [h.2 g hg] at E;exact E

theorem actual_word_gauge_cohomology{n N:ℕ}(G:Set (Units (ColorMat N)))(v:ColoredWord n N)
 (hv:wordGaugePhysical G v)(hq:wordLift N (wordQ n) v=0):
 wordGaugePhysical G (wordLift N (wordProj n) v)∧
 wordLift N (wordH n) (wordLift N (wordProj n) v)=0∧
 wordGaugePhysical G (wordLift N (wordS n) (wordLift N (wordInv n) v))∧
 v=wordLift N (wordProj n) v+wordLift N (wordQ n) (wordLift N (wordS n) (wordLift N (wordInv n) v)):=by
 exact ⟨wordGauge_preserve G _ (fun j=>wordDiag_comm _ _ (wordCentral_h j)) v hv,colored_proj_h_zero v,
   wordGauge_preserve G _ wordCentral_s _ (wordGauge_preserve G _ (fun j=>wordDiag_comm _ _ (wordCentral_h j)) v hv),
   colored_closed_decomp v hq⟩
#print axioms actual_colorWordGauge
#print axioms colored_homotopy_all
#print axioms actual_word_gauge_cohomology
end AdS5CFT4.SUSY.Singleton.IndexDifferential
