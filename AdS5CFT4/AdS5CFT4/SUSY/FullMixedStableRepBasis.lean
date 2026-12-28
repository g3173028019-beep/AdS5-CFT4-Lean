import AdS5CFT4.SUSY.FullMixedOrbitRecovery
import AdS5CFT4.SUSY.FullMixedOrbitLine
/-! Genuine stable finite-color basis theorem, stated for any
choice of one NONZERO representative of each surviving
flavor-decorated orbit. Linear independence follows from
the actual inventory/recovery projections, not a formal
necklace basis. Spanning uses the actual rank-one orbit line. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical

lemma orbit_refl {K L m:ℕ}(a:Fin m→Label K L)(π:Equiv.Perm (Fin m)):
    labelOrbit a a π π:=⟨1,by rfl,by apply Equiv.ext;intro i;rfl⟩

def traceAt {K L N m:ℕ}(t:TraceTag K L m):Mix K L N:=
  suPermTrace t.1 t.2
def coordAt {K L m:ℕ}(t:TraceTag K L m):TraceCoord K L m:=tagVector t.1 t.2

lemma different_orbits_independent {ι:Type*}{K L N m:ℕ}(h:m+2≤N)
    (r:ι→TraceTag K L m)
    (U:∀i j,labelOrbit (r i).1 (r j).1 (r i).2 (r j).2→i=j)
    (NZ:∀i,traceAt (N:=N) (r i)≠0):
    LinearIndependent ℂ (fun i=>traceAt (N:=N) (r i)):=by
  rw [linearIndependent_iff]
  intro l H
  let L:(ι→₀ℂ)→ₗ[ℂ]TraceCoord K L m:=Finsupp.linearCombination ℂ (fun i=>coordAt (r i))
  have M:(traceSynthesis (N:=N)).comp L=
      Finsupp.linearCombination ℂ (fun i=>traceAt (N:=N) (r i)):=by
    apply Finsupp.lhom_ext
    intro i z
    simp only [LinearMap.comp_apply,L,Finsupp.linearCombination_single,map_smul,coordAt,traceAt,tagSynthesis]
  have Z:traceSynthesis (N:=N) (L l)=0:=by
    change ((traceSynthesis (N:=N)).comp L) l=0
    rwa [M]
  apply Finsupp.ext
  intro i
  have S:(orbitPart (r i).1 (r i).2).comp L=
      (Finsupp.lapply i: (ι→₀ℂ)→ₗ[ℂ]ℂ).smulRight (coordAt (r i)):=by
    apply Finsupp.lhom_ext
    intro j z
    simp only [LinearMap.comp_apply,L,Finsupp.linearCombination_single,LinearMap.smulRight_apply,
      Finsupp.lapply_apply]
    have T:z • coordAt (r j)=Finsupp.single (r j) z:=by
      simp [coordAt,tagVector,Finsupp.smul_single]
    rw [T,orbitPart,selectPart_single]
    by_cases J:j=i
    · subst j
      rw [if_pos (orbit_refl _ _),←T]
      simp
    · rw [if_neg (fun E=>J (U j i E))]
      simp [J]
  have G:=stable_orbit_relation h (by omega:0<N) (r i).1 (r i).2 (L l) Z
  have R:=LinearMap.congr_fun S l
  change orbitPart (r i).1 (r i).2 (L l)=l i • coordAt (r i) at R
  rw [R,map_smul,coordAt,tagSynthesis] at G
  exact (smul_eq_zero.mp G).resolve_right (NZ i)

lemma same_orbit_proportional {K L N m:ℕ}(h:m+2≤N)(t r:TraceTag K L m)
    (O:labelOrbit t.1 r.1 t.2 r.2)(R:traceAt (N:=N) r≠0):
    ∃c:ℂ,traceAt (N:=N) t=c • traceAt (N:=N) r:=by
  obtain ⟨u,H⟩:=orbit_actual_line (M:=N) h (by omega) r.1 r.2
  obtain ⟨c,C⟩:=H t.1 t.2 O
  obtain ⟨d,D⟩:=H r.1 r.2 (orbit_refl _ _)
  have DN:d≠0:=by
    intro Z
    exact R (by simp [traceAt,D,Z])
  refine ⟨c*d⁻¹,?_⟩
  change suPermTrace (N:=N) t.1 t.2=(c*d⁻¹) • suPermTrace r.1 r.2
  rw [C,D,smul_smul, mul_assoc,inv_mul_cancel₀ DN,mul_one]

theorem representatives_span {ι:Type*}{K L N m:ℕ}(h:m+2≤N)
    (r:ι→TraceTag K L m)
    (NZ:∀i,traceAt (N:=N) (r i)≠0)
    (C:∀t:TraceTag K L m,traceAt (N:=N) t≠0→∃i,labelOrbit t.1 (r i).1 t.2 (r i).2):
    Submodule.span ℂ (Set.range fun i=>traceAt (N:=N) (r i))=
      Submodule.span ℂ (Set.range (traceAt (K:=K) (L:=L) (N:=N) (m:=m))):=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨r i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    by_cases Z:traceAt (N:=N) t=0
    · rw [Z];exact Submodule.zero_mem _
    · obtain ⟨i,O⟩:=C t Z
      obtain ⟨c,E⟩:=same_orbit_proportional h t (r i) O (NZ i)
      rw [E]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i,rfl⟩)

#print axioms different_orbits_independent
#print axioms representatives_span
end AdS5CFT4.SUSY.FullMixed
