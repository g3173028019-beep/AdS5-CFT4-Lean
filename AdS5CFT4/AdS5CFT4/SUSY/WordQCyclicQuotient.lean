import AdS5CFT4.SUSY.WordQColor
/-! Exact linear quotient by the graded cyclic relabeling relation.
The theorem takes explicit commutation with the actual
differential, homotopy and projector, not an assumption that the
quotient itself has a Hodge decomposition. No interacting or full
trace quotient (trace identities) is included here. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential

def wordCyclicRel{n N:ℕ}(T:WCOp n N):Submodule ℂ (ColoredWord n N):=
 LinearMap.range (T-1)
lemma cyclicRel_preserve{n N:ℕ}(T A:WCOp n N)(h:A*T=T*A)
 {v:ColoredWord n N}(hv:v∈wordCyclicRel T):A v∈wordCyclicRel T:=by
 rcases hv with ⟨u,rfl⟩
 refine ⟨A u,?_⟩
 have E:=LinearMap.congr_fun h u
 change A (T u)=T (A u) at E
 change T (A u)-A u=A (T u-u)
 rw [map_sub,E]

theorem word_cyclic_closed_harmonic{n N:ℕ}(T:WCOp n N)
 (hS:wordLift N (wordS n)*T=T*wordLift N (wordS n))
 (hI:wordLift N (wordInv n)*T=T*wordLift N (wordInv n))
 (v:ColoredWord n N)(hv:wordLift N (wordQ n) v∈wordCyclicRel T):
 wordLift N (wordH n) (wordLift N (wordProj n) v)=0 ∧
 wordLift N (wordQ n) (wordLift N (wordProj n) v)=0 ∧
 v-wordLift N (wordProj n) v-
 wordLift N (wordQ n) (wordLift N (wordS n) (wordLift N (wordInv n) v))∈wordCyclicRel T:=by
 refine ⟨colored_proj_h_zero v,colored_proj_q_zero v,?_⟩
 have E:=LinearMap.congr_fun (colored_homotopy_all n N) v
 change v=wordLift N (wordProj n) v+
   wordLift N (wordQ n) (wordLift N (wordS n) (wordLift N (wordInv n) v))+
   wordLift N (wordS n) (wordLift N (wordInv n) (wordLift N (wordQ n) v)) at E
 have R:=cyclicRel_preserve T _ hS (cyclicRel_preserve T _ hI hv)
 -- Apply the equality to the leading v alone, preserving the primitive.
 -- The elementary rearrangement is independent of the quotient.
 have O:v-wordLift N (wordProj n) v-
     wordLift N (wordQ n) (wordLift N (wordS n) (wordLift N (wordInv n) v))=
     wordLift N (wordS n) (wordLift N (wordInv n) (wordLift N (wordQ n) v)):=by
  apply (sub_eq_iff_eq_add).2
  apply (sub_eq_iff_eq_add).2
  calc
   v=_:=E
   _=_:=by abel
 rw [O]
 exact R

theorem word_cyclic_harmonic_unique{n N:ℕ}(T:WCOp n N)
 (hP:wordLift N (wordProj n)*T=T*wordLift N (wordProj n))
 (v w u:ColoredWord n N)(hv:wordLift N (wordH n) v=0)
 (hw:wordLift N (wordH n) w=0)
 (he:v-w-wordLift N (wordQ n) u∈wordCyclicRel T):
 v-w∈wordCyclicRel T:=by
 have E:=cyclicRel_preserve T _ hP he
 rw [map_sub,map_sub,colored_proj_harmonic v hv,colored_proj_harmonic w hw,
   colored_proj_exact_zero,sub_zero] at E
 exact E
#print axioms word_cyclic_closed_harmonic
#print axioms word_cyclic_harmonic_unique
end AdS5CFT4.SUSY.Singleton.IndexDifferential
