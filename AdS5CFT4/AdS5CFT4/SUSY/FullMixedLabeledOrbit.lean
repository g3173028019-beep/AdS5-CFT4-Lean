import AdS5CFT4.SUSY.FullMixedStableGraph
/-! Actual stable occupation inventories resolve the full
flavor-decorated directed cycle graph, including repeated odd
labels. This geometric matching does not assume their signs
or nonvanishing of the corresponding fermionic trace state. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Equiv.Perm Finset
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag actual_Weyl_orbit_iff)
open scoped Classical
def labelOrbit {K L m:ℕ}(a b:Fin m→Label K L)(π ρ:Equiv.Perm (Fin m)):Prop:=
  ∃τ:Equiv.Perm (Fin m),a=b∘τ ∧ π=reorderTrace ρ τ

theorem labeled_graph_match {K L N m:ℕ}(a b:Fin m→Label K L)(π ρ:Equiv.Perm (Fin m))
    (u v:Fin m→Fin N)(V:Function.Injective v)
    (H:∀p:MMode K L N,(List.ofFn (colorWord a π u)).count p=
      (List.ofFn (colorWord b ρ v)).count p):
    ∃τ:Equiv.Perm (Fin m),a=b∘τ ∧ u=v∘τ ∧ π=reorderTrace ρ τ:=by
  obtain ⟨τ,E⟩:=(actual_Weyl_orbit_iff _ _).mp (count_bag_eq _ _ H)
  have F:∀i,a i=b (τ i):=fun i=>congrArg (fun p:MMode K L N=>p.1) (congrFun E i)
  have A:∀i,u i=v (τ i):=fun i=>congrArg (fun p:MMode K L N=>p.2.1) (congrFun E i)
  have B:∀i,u (π i)=v (ρ (τ i)):=fun i=>congrArg (fun p:MMode K L N=>p.2.2) (congrFun E i)
  have D:∀i,τ (π i)=ρ (τ i):=fun i=>V ((A (π i)).symm.trans (B i))
  refine ⟨τ,funext F,funext A,?_⟩
  apply Equiv.ext
  intro i
  rw [reorderTrace]
  change π i=τ.symm (ρ (τ i))
  rw [←D,Equiv.symm_apply_apply]

lemma graph_relabel {K L N m:ℕ}(b:Fin m→Label K L)(ρ τ:Equiv.Perm (Fin m))(v:Fin m→Fin N):
    colorWord (b∘τ) (reorderTrace ρ τ) (v∘τ)=colorWord b ρ v∘τ:=by
  funext i
  simp [colorWord,reorderTrace,Function.comp_def]

lemma graph_relabel_count {K L N m:ℕ}(b:Fin m→Label K L)(ρ τ:Equiv.Perm (Fin m))(v:Fin m→Fin N)
    (p:MMode K L N):
    (List.ofFn (colorWord (b∘τ) (reorderTrace ρ τ) (v∘τ))).count p=
      (List.ofFn (colorWord b ρ v)).count p:=by
  rw [graph_relabel]
  exact (τ.ofFn_comp_perm (colorWord b ρ v)).count_eq p

def orbitSlice {K L N m:ℕ}(h:m≤N)(b:Fin m→Label K L)(ρ:Equiv.Perm (Fin m))
    (ctr:MMode K L N→ℕ):Prop:=
  ∃τ:Equiv.Perm (Fin m),∀p,ctr p=(List.ofFn (colorWord b ρ (fixedColors h τ))).count p

theorem orbitSlice_word {K L N m:ℕ}(h:m≤N)(b:Fin m→Label K L)(ρ:Equiv.Perm (Fin m))
    (a:Fin m→Label K L)(π:Equiv.Perm (Fin m))(u:Fin m→Fin N):
    orbitSlice h b ρ (fun p=>(List.ofFn (colorWord a π u)).count p)↔
      stableColor h u∧labelOrbit a b π ρ:=by
  constructor
  · rintro ⟨τ,H⟩
    obtain ⟨σ,E,A,B⟩:=labeled_graph_match a b π ρ u (fixedColors h τ) (fixed_injective h τ) H
    refine ⟨⟨σ.trans τ,?_⟩,⟨σ,E,B⟩⟩
    rw [A];rfl
  · rintro ⟨⟨ν,rfl⟩,⟨σ,rfl,rfl⟩⟩
    refine ⟨σ.symm.trans ν,?_⟩
    intro p
    have E:fixedColors h ν=fixedColors h (σ.symm.trans ν)∘σ:=by
      funext i
      simp [fixedColors,Function.comp_def]
    conv_lhs => rw [E]
    exact graph_relabel_count b ρ σ _ p

#print axioms labeled_graph_match
#print axioms orbitSlice_word
end AdS5CFT4.SUSY.FullMixed
