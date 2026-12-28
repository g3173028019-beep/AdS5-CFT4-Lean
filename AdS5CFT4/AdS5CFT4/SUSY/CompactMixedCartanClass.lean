import AdS5CFT4.SUSY.CompactMixedCartanRead
import AdS5CFT4.SUSY.CompactMixedHarmonicRep
import AdS5CFT4.SUSY.FermionicTraceTopCoefficient
/-! Nonzero physical two-odd-trace harmonic class at every actual
rank N≥3, via an explicit diagonal evaluation that kills all mixed
F-term preimages. No quotient independence or protection assumed. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
open FermionicTracePolarization in
lemma χmark_top_read:topCoeff 2 (χmark 0*χmark 1)=1:=by
  have E:FermionicTracePolarization.top 2=χmark 0*χmark 1:=by
    rw [FermionicTracePolarization.top,ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_succ_apply]
    simp [χmark,FermionicTracePolarization.eVec,Matrix.vecTail]
  rw [←E,top_read]

theorem oddTraceProduct_not_relation{N:ℕ}(hN:3≤N):
    oddTraceProduct N∉relationSpan N:=by
  intro h
  let a:Fin N:=⟨0,by omega⟩
  let b:Fin N:=⟨1,by omega⟩
  have hab:a≠b:=by intro E;have := congrArg Fin.val E;norm_num [a,b] at this
  have E:=actual_marker_annihilates_relations a b h
  rw [actual_oddTraceProduct_marker a b hab] at E
  have J:=congrArg (FermionicTracePolarization.topCoeff 2) E
  rw [map_smul,χmark_top_read,map_zero,smul_eq_mul,mul_one] at J
  have K:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have L:(N:ℂ)=(2:ℂ):=by
    field_simp [K] at J
    linear_combination J/2
  have M:N=2:=by exact_mod_cast L
  omega

theorem actual_nonzero_oddTrace_harmonic{N:ℕ}(hN:3≤N):
    ∃q:physicalCut N 5,q≠0∧physicalH N 5 q=0∧
      oddTraceProduct N-(q:Mix N)∈relationSpan N:=by
  let v:physicalCut N 5:=⟨oddTraceProduct N,actual_oddTraceProduct_physical (by omega)⟩
  obtain ⟨q,hq,hr⟩:=actual_harmonic_rep (N:=N) (by omega) 5 v
  have E:oddTraceProduct N-(q:Mix N)∈relationSpan N:=relationCut_mem.mp hr
  refine ⟨q,?_,hq,E⟩
  intro H
  rw [H] at E
  change oddTraceProduct N-0∈relationSpan N at E
  rw [sub_zero] at E
  exact oddTraceProduct_not_relation hN E

#print axioms χmark_top_read
#print axioms oddTraceProduct_not_relation
#print axioms actual_nonzero_oddTrace_harmonic
end AdS5CFT4.SUSY.CompactMixed
