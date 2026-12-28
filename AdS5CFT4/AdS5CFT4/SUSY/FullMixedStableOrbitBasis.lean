import AdS5CFT4.SUSY.FullMixedStableRepBasis
import AdS5CFT4.SUSY.FullMixedStableCriterion
import AdS5CFT4.SUSY.AllRankColorPhysicalSpan
/-! Complete stable finite-color mixed physical trace basis.
The index set consists of the SURVIVING labeled conjugacy
orbits, not all formal trace words. Existence of representatives,
finite indexing, actual linear independence and spanning the
whole homogeneous Gauss-singlet sector are all explicit.
No low-rank basis is inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical

lemma orbit_symm {K L m:ℕ}(a b:Fin m→Label K L)(π ρ:Equiv.Perm (Fin m))
    (H:labelOrbit a b π ρ):labelOrbit b a ρ π:=by
  obtain ⟨τ,A,B⟩:=H
  refine ⟨τ.symm,?_ ,?_⟩
  · rw [A]
    funext i
    simp [Function.comp_def]
  · rw [B]
    apply Equiv.ext
    intro i
    simp [reorderTrace]

lemma orbit_trans {K L m:ℕ}(a b c:Fin m→Label K L)(π ρ σ:Equiv.Perm (Fin m))
    (H:labelOrbit a b π ρ)(J:labelOrbit b c ρ σ):labelOrbit a c π σ:=by
  obtain ⟨τ,A,B⟩:=H
  obtain ⟨ν,C,D⟩:=J
  refine ⟨τ.trans ν,?_,?_⟩
  · rw [A,C];rfl
  · rw [B,D]
    apply Equiv.ext
    intro i
    simp [reorderTrace]

def graphSetoid (K L m:ℕ):Setoid (TraceTag K L m) where
  r t s:=labelOrbit t.1 s.1 t.2 s.2
  iseqv:=⟨fun t=>orbit_refl _ _,fun H=>orbit_symm _ _ _ _ H,fun H J=>orbit_trans _ _ _ _ _ _ H J⟩

def GraphOrbit (K L m:ℕ):Type:=Quotient (graphSetoid K L m)
def orbitClass {K L m:ℕ}(t:TraceTag K L m):GraphOrbit K L m:=Quotient.mk _ t
def LiveOrbit (K L N m:ℕ):Type:=
  {q:GraphOrbit K L m // ∃t:TraceTag K L m,orbitClass t=q∧traceAt (N:=N) t≠0}

def liveRep {K L N m:ℕ}(q:LiveOrbit K L N m):TraceTag K L m:=Classical.choose q.property
lemma rep_class {K L N m:ℕ}(q:LiveOrbit K L N m):
    orbitClass (liveRep q)=q.val:=(Classical.choose_spec q.property).1
lemma rep_nonzero {K L N m:ℕ}(q:LiveOrbit K L N m):
    traceAt (N:=N) (liveRep q)≠0:=(Classical.choose_spec q.property).2

lemma rep_unique {K L N m:ℕ}(q s:LiveOrbit K L N m)
    (H:labelOrbit (liveRep q).1 (liveRep s).1 (liveRep q).2 (liveRep s).2):q=s:=by
  apply Subtype.ext
  rw [←rep_class q,←rep_class s]
  exact Quotient.sound (s:=graphSetoid _ _ _) H

lemma liveRep_injective {K L N m:ℕ}:Function.Injective (liveRep (K:=K) (L:=L) (N:=N) (m:=m)):=by
  intro q s E
  apply rep_unique
  rw [E]
  exact orbit_refl _ _

instance {K L N m:ℕ}:Finite (LiveOrbit K L N m):=
  Finite.of_injective liveRep liveRep_injective

lemma rep_covers {K L N m:ℕ}(t:TraceTag K L m)(H:traceAt (N:=N) t≠0):
    ∃q:LiveOrbit K L N m,labelOrbit t.1 (liveRep q).1 t.2 (liveRep q).2:=by
  let q:LiveOrbit K L N m:=⟨orbitClass t,⟨t,rfl,H⟩⟩
  refine ⟨q,?_⟩
  exact Quotient.exact (s:=graphSetoid K L m) (rep_class q).symm

theorem live_orbit_rank_free {K L N M m:ℕ}(h:m+2≤N)(j:m+2≤M)(t:TraceTag K L m):
    traceAt (N:=N) t≠0 ↔ traceAt (N:=M) t≠0:=by
  unfold traceAt
  rw [←tagSynthesis (N:=N),←tagSynthesis (N:=M)]
  exact not_congr (stable_kernel_rank_free h j _)

theorem actual_stable_orbit_basis {K L N m:ℕ}(h:m+2≤N):
    LinearIndependent ℂ (fun q:LiveOrbit K L N m=>traceAt (N:=N) (liveRep q)) ∧
      ∀v:Mix K L N,
      (v∈StableColor.wordSpan K L N m ∧ ∀a b:Fin N,G a b v=0) ↔
        v∈Submodule.span ℂ (Set.range fun q:LiveOrbit K L N m=>traceAt (N:=N) (liveRep q)):=by
  refine ⟨different_orbits_independent h liveRep rep_unique rep_nonzero,?_⟩
  intro v
  rw [representatives_span h liveRep rep_nonzero rep_covers]
  exact StableColor.full_gauss_iff_trace v

#print axioms live_orbit_rank_free
#print axioms actual_stable_orbit_basis
end AdS5CFT4.SUSY.FullMixed
