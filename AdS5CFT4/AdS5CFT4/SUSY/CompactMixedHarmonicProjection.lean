import AdS5CFT4.SUSY.CompactMixedHarmonicQuotient
/-! The canonical representative map is actually linear, with
kernel exactly the literal relation cut and image exactly the
physical zero eigenspace. This gives the linear quotient dictionary
without needing a special trace-coordinate basis. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

theorem actual_harmonic_add{N:ℕ}(hN:0<N)(l:ℕ)(v w:physicalCut N l):
    harmonicRep hN l (v+w)=harmonicRep hN l v+harmonicRep hN l w:=by
  apply harmonicRep_read hN l
  · rw [map_add,(harmonicRep_spec hN l v).1,(harmonicRep_spec hN l w).1,add_zero]
  · have X:(v:Mix N)-(harmonicRep hN l v:Mix N)∈relationSpan N:=
      relationCut_mem.mp (harmonicRep_spec hN l v).2
    have Y:(w:Mix N)-(harmonicRep hN l w:Mix N)∈relationSpan N:=
      relationCut_mem.mp (harmonicRep_spec hN l w).2
    have Z:= (relationSpan N).add_mem X Y
    have Q:(v:Mix N)-(harmonicRep hN l v:Mix N)+((w:Mix N)-(harmonicRep hN l w:Mix N))=
      ((v+w-(harmonicRep hN l v+harmonicRep hN l w):physicalCut N l):Mix N):=by
      change _=(v:Mix N)+(w:Mix N)-((harmonicRep hN l v:Mix N)+(harmonicRep hN l w:Mix N))
      abel
    rw [Q] at Z
    exact relationCut_mem.mpr Z

theorem actual_harmonic_smul{N:ℕ}(hN:0<N)(l:ℕ)(z:ℂ)(v:physicalCut N l):
    harmonicRep hN l (z • v)=z • harmonicRep hN l v:=by
  apply harmonicRep_read hN l
  · rw [map_smul,(harmonicRep_spec hN l v).1,smul_zero]
  · have X:(v:Mix N)-(harmonicRep hN l v:Mix N)∈relationSpan N:=
      relationCut_mem.mp (harmonicRep_spec hN l v).2
    have Y: z • ((v:Mix N)-(harmonicRep hN l v:Mix N))∈relationSpan N:=
      (relationSpan N).smul_mem z X
    rw [smul_sub] at Y
    exact relationCut_mem.mpr Y

def actualHarmonicProjection{N:ℕ}(hN:0<N)(l:ℕ):Module.End ℂ (physicalCut N l) where
  toFun:=harmonicRep hN l
  map_add':=actual_harmonic_add hN l
  map_smul':=actual_harmonic_smul hN l

theorem actual_projection_kernel{N:ℕ}(hN:0<N)(l:ℕ):
    LinearMap.ker (actualHarmonicProjection hN l)=relationCut N l:=by
  ext v
  rw [LinearMap.mem_ker]
  change harmonicRep hN l v=0↔v∈relationCut N l
  have H:=actual_harmonic_class_read hN l v 0
  have E:harmonicRep hN l 0=0:=by
    apply harmonicRep_read hN l
    · exact map_zero _
    · apply relationCut_mem.mpr
      change (0:Mix N)-0∈relationSpan N
      rw [sub_zero]
      exact (relationSpan N).zero_mem
  have K:v-(0:physicalCut N l)=v:=by
    apply Subtype.ext
    change (v:Mix N)-0=(v:Mix N)
    rw [sub_zero]
  rw [E,K] at H
  exact H

theorem actual_projection_range{N:ℕ}(hN:0<N)(l:ℕ):
    LinearMap.range (actualHarmonicProjection hN l)=LinearMap.ker (physicalH N l):=by
  apply le_antisymm
  · rintro v ⟨w,rfl⟩
    exact LinearMap.mem_ker.mpr (harmonicRep_spec hN l w).1
  · intro v hv
    refine ⟨v,?_⟩
    apply harmonicRep_read hN l v v (LinearMap.mem_ker.mp hv)
    apply relationCut_mem.mpr
    change (v:Mix N)-(v:Mix N)∈relationSpan N
    rw [sub_self]
    exact (relationSpan N).zero_mem

#print axioms actual_harmonic_add
#print axioms actual_projection_kernel
#print axioms actual_projection_range
end AdS5CFT4.SUSY.CompactMixed
