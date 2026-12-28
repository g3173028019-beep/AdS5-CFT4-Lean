import AdS5CFT4.SUSY.CompactMixedPhysicalDecomposition
/-! Actual finite-color mixed relation quotient of a fixed physical
length. Unique harmonic representative from the literal one-loop
normal-ordered operator. This is linear, not an all-coupling ring. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency true

def relationCut(N l:ℕ):Submodule ℂ (physicalCut N l):=
  (relationSpan N).comap (physicalCut N l).subtype

lemma relationCut_mem{N l:ℕ}{v:physicalCut N l}:v∈relationCut N l↔(v:Mix N)∈relationSpan N:=Iff.rfl

theorem actual_physical_range_relation{N l:ℕ}:
    LinearMap.range (physicalH N l) ≤ relationCut N l:=by
  rintro x ⟨y,rfl⟩
  exact actual_H_range_relation _

theorem actual_harmonic_rep{N:ℕ}(hN:0<N)(l:ℕ)(v:physicalCut N l):
    ∃q:physicalCut N l,physicalH N l q=0∧v-q∈relationCut N l:=by
  have hv:v∈LinearMap.ker (physicalH N l) ⊔ LinearMap.range (physicalH N l):=by
    rw [physical_ker_range_complete hN l]
    exact Submodule.mem_top
  obtain ⟨q,hq,r,hr,h⟩:=Submodule.mem_sup.mp hv
  refine ⟨q,LinearMap.mem_ker.mp hq,?_⟩
  have K:v-q=r:=by rw [←h];abel
  rw [K]
  exact actual_physical_range_relation hr

theorem actual_physical_relation_range{N:ℕ}(hN:0<N)(l:ℕ):
    relationCut N l=LinearMap.range (physicalH N l):=by
  apply le_antisymm _ actual_physical_range_relation
  intro v hv
  have hs:v∈LinearMap.ker (physicalH N l) ⊔ LinearMap.range (physicalH N l):=by
    rw [physical_ker_range_complete hN l];exact Submodule.mem_top
  obtain ⟨k,hk,r,hr,he⟩:=Submodule.mem_sup.mp hs
  have hkrel:k∈relationCut N l:=by
    have J:v-r=k:=by rw [←he];abel
    have R:r∈relationCut N l:=actual_physical_range_relation hr
    have Vv:(v:Mix N)∈relationSpan N:=relationCut_mem.mp hv
    have Rv:(r:Mix N)∈relationSpan N:=relationCut_mem.mp R
    have Q:(v:Mix N)-(r:Mix N)∈relationSpan N:=(relationSpan N).sub_mem Vv Rv
    have E:(v:Mix N)-(r:Mix N)=(k:Mix N):=congrArg (fun z:physicalCut N l=>(z:Mix N)) J
    rw [E] at Q
    exact relationCut_mem.mpr Q
  have hkzero:physicalH N l k=0:=LinearMap.mem_ker.mp hk
  have hkval:H N (k:Mix N)=0:=congrArg (fun v:physicalCut N l=>(v:Mix N)) hkzero
  have hkrval:(k:Mix N)∈relationSpan N:=relationCut_mem.mp hkrel
  have hvzero:(k:Mix N)=0:=actual_relation_no_harmonic hN hkval hkrval
  have hkz:k=0:=Subtype.ext hvzero
  rw [hkz,zero_add] at he
  rw [←he]
  exact hr

#print axioms actual_harmonic_rep
#print axioms actual_physical_relation_range
end AdS5CFT4.SUSY.CompactMixed
