import AdS5CFT4.SUSY.FullMixedPlanarParity
import AdS5CFT4.SUSY.FullMixedOffDiagMarker
import AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits
/-! A common finite multiset-permutation lemma (reused from
4/3; no 3d physics) identifies the actual combined mode counts.
For a graph with distinct embedded colors, any matching word
has exactly the same trace permutation up to conjugation.
This statement includes repeated flavor labels and odd modes:
only the actual combined occupancy counts are used. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Equiv.Perm Finset
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag actual_Weyl_orbit_iff)
open scoped Classical
def fixedColors {m N:ℕ}(h:m≤N)(τ:Equiv.Perm (Fin m)):Fin m→Fin N:=Fin.castLE h ∘ τ
lemma fixed_injective {m N:ℕ}(h:m≤N)(τ:Equiv.Perm (Fin m)):
    Function.Injective (fixedColors h τ):=(Fin.castLE_injective h).comp τ.injective

theorem count_bag_eq {A:Type*}[Fintype A][DecidableEq A][BEq A][LawfulBEq A]{m:ℕ}(u v:Fin m→A)
    (H:∀p,(List.ofFn u).count p=(List.ofFn v).count p):bag u=bag v:=by
  apply Subtype.ext
  change (List.ofFn u:Multiset A)=List.ofFn v
  exact Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr H)

theorem graph_match {K L N m:ℕ}(a b:Fin m→Label K L)(π ρ:Equiv.Perm (Fin m))
    (u v:Fin m→Fin N)(V:Function.Injective v)
    (H:∀p:MMode K L N,(List.ofFn (colorWord a π u)).count p=
      (List.ofFn (colorWord b ρ v)).count p):
    ∃τ:Equiv.Perm (Fin m),u=v∘τ ∧ π=reorderTrace ρ τ :=by
  obtain ⟨τ,E⟩:=(actual_Weyl_orbit_iff _ _).mp (count_bag_eq _ _ H)
  have A:∀i,u i=v (τ i):=fun i=>congrArg (fun p:MMode K L N=>p.2.1) (congrFun E i)
  have B:∀i,u (π i)=v (ρ (τ i)):=fun i=>congrArg (fun p:MMode K L N=>p.2.2) (congrFun E i)
  have D:∀i,τ (π i)=ρ (τ i):=fun i=>V ((A (π i)).symm.trans (B i))
  refine ⟨τ,funext A,?_⟩
  apply Equiv.ext
  intro i
  rw [reorderTrace]
  change π i=τ.symm (ρ (τ i))
  rw [←D,Equiv.symm_apply_apply]

def stableColor {N m:ℕ}(h:m≤N)(u:Fin m→Fin N):Prop:=∃τ:Equiv.Perm (Fin m),u=fixedColors h τ
def signedSlice {K L N m:ℕ}(h:m≤N)(s:ℤˣ)(ctr:MMode K L N→ℕ):Prop:=
  ∃(a:Fin m→Label K L)(π τ:Equiv.Perm (Fin m)),sign π=s ∧
    ∀p,ctr p=(List.ofFn (colorWord a π (fixedColors h τ))).count p

theorem signedSlice_word {K L N m:ℕ}(h:m≤N)(s:ℤˣ)(a:Fin m→Label K L)
    (π:Equiv.Perm (Fin m))(u:Fin m→Fin N):
    signedSlice h s (fun p=>(List.ofFn (colorWord a π u)).count p)↔
        stableColor h u∧sign π=s:=by
  constructor
  · rintro ⟨b,ρ,τ,E,H⟩
    obtain ⟨σ,A,B⟩:=graph_match a b π ρ u (fixedColors h τ) (fixed_injective h τ) H
    refine ⟨⟨σ.trans τ,?_⟩,?_⟩
    · rw [A]
      rfl
    · rw [B,sign_reorderTrace,E]
  · rintro ⟨⟨τ,rfl⟩,E⟩
    exact ⟨a,π,τ,E,fun p=>rfl⟩

lemma fixed_clean {N m:ℕ}(h:m≤N)(π τ:Equiv.Perm (Fin m)):
    cleanGraph π (fixedColors h τ)↔∀i,π i≠i:=by
  unfold cleanGraph
  simp [Function.Injective.eq_iff (fixed_injective h τ),eq_comm]

#print axioms graph_match
#print axioms signedSlice_word
#print axioms fixed_clean
end AdS5CFT4.SUSY.FullMixed
