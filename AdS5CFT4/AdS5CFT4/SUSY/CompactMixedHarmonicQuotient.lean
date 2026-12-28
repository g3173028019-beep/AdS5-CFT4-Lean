import AdS5CFT4.SUSY.CompactMixedHarmonicRep
/-! The unique physical harmonic representative of every actual
mixed relation class, expressed directly by the relation difference.
No new choice of a trace basis or quotient metric is assumed. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma relationCut_sub{N l:ℕ}{x y:physicalCut N l}
    (hx:x∈relationCut N l)(hy:y∈relationCut N l):x-y∈relationCut N l:=
  relationCut_mem.mpr ((relationSpan N).sub_mem (relationCut_mem.mp hx) (relationCut_mem.mp hy))

theorem actual_harmonic_class_unique{N:ℕ}(hN:0<N)(l:ℕ)(v:physicalCut N l):
    ∃!q:physicalCut N l,physicalH N l q=0∧v-q∈relationCut N l:=by
  obtain ⟨q,hq,hr⟩:=actual_harmonic_rep hN l v
  refine ⟨q,⟨hq,hr⟩,?_⟩
  intro w hw
  have hW:H N (w:Mix N)=0:=congrArg (fun z:physicalCut N l=>(z:Mix N)) hw.1
  have hQ:H N (q:Mix N)=0:=congrArg (fun z:physicalCut N l=>(z:Mix N)) hq
  have hJ:w-q∈relationCut N l:=by
    have E:(v-q)-(v-w)=w-q:=by abel
    exact E ▸ relationCut_sub hr hw.2
  have hKv:H N ((w-q:physicalCut N l):Mix N)=0:=by
    change H N ((w:Mix N)-(q:Mix N))=0
    rw [map_sub,hW,hQ,sub_zero]
  have hJv:((w-q:physicalCut N l):Mix N)∈relationSpan N:=relationCut_mem.mp hJ
  have h0v:((w-q:physicalCut N l):Mix N)=0:=actual_relation_no_harmonic hN hKv hJv
  have h0:(w-q:physicalCut N l)=0:=Subtype.ext h0v
  exact sub_eq_zero.mp h0

def harmonicRep{N:ℕ}(hN:0<N)(l:ℕ)(v:physicalCut N l):physicalCut N l:=
  Classical.choose (actual_harmonic_class_unique hN l v).exists

lemma harmonicRep_spec{N:ℕ}(hN:0<N)(l:ℕ)(v:physicalCut N l):
    physicalH N l (harmonicRep hN l v)=0∧v-harmonicRep hN l v∈relationCut N l:=
  Classical.choose_spec (actual_harmonic_class_unique hN l v).exists

theorem harmonicRep_read{N:ℕ}(hN:0<N)(l:ℕ)(v q:physicalCut N l)
    (hq:physicalH N l q=0)(hr:v-q∈relationCut N l):harmonicRep hN l v=q:=by
  obtain ⟨r,hr0,hu⟩:=actual_harmonic_class_unique hN l v
  exact (hu _ (harmonicRep_spec hN l v)).trans (hu q ⟨hq,hr⟩).symm

theorem actual_harmonic_class_read{N:ℕ}(hN:0<N)(l:ℕ)(v w:physicalCut N l):
    harmonicRep hN l v=harmonicRep hN l w↔v-w∈relationCut N l:=by
  constructor
  · intro h
    have E:=relationCut_sub (harmonicRep_spec hN l v).2 (harmonicRep_spec hN l w).2
    rw [h] at E
    have K:(v-harmonicRep hN l w)-(w-harmonicRep hN l w)=v-w:=by abel
    exact K ▸ E
  · intro h
    have E:v-harmonicRep hN l w∈relationCut N l:=by
      have X:(v:Mix N)-(w:Mix N)∈relationSpan N:=relationCut_mem.mp h
      have Y:(w:Mix N)-(harmonicRep hN l w:Mix N)∈relationSpan N:=
        relationCut_mem.mp (harmonicRep_spec hN l w).2
      have Z:= (relationSpan N).add_mem X Y
      have Q:(v:Mix N)-(w:Mix N)+((w:Mix N)-(harmonicRep hN l w:Mix N))=
          (v:Mix N)-(harmonicRep hN l w:Mix N):=by abel
      rw [Q] at Z
      exact relationCut_mem.mpr Z
    exact harmonicRep_read hN l v _ (harmonicRep_spec hN l w).1 E

#print axioms actual_harmonic_class_unique
#print axioms actual_harmonic_class_read
end AdS5CFT4.SUSY.CompactMixed
