import AdS5CFT4.SUSY.SU2HolomorphicTraceFlavorStable

/-! Actual cyclic flavor module of each nonzero highest
trace state. Every element is a linear combination of
literal polynomial derivative words. The physical
Hamiltonian is the same scalar on the entire module. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative
open MvPolynomial Finset Set
open scoped BigOperators

def applyFlavorWord(w:List (Fin 3×Fin 3))(p:Three):Three:=
  match w with
  | [] => p
  | i::w => flavorE i.1 i.2 (applyFlavorWord w p)

def cyclicFlavor(p:Three):Submodule ℂ Three:=
  Submodule.span ℂ {v|∃w:List (Fin 3×Fin 3),v=applyFlavorWord w p}

lemma cyclic_contains(p:Three):p∈cyclicFlavor p:=
  Submodule.subset_span ⟨[],rfl⟩

lemma actual_flavor_word_trace(n:ℕ)(p:Three)(P:p∈actualTraceSpace n)(w:List (Fin 3×Fin 3)):
    applyFlavorWord w p∈actualTraceSpace n:=by
  induction w with
  |nil=>exact P
  |cons i w ih=>exact actual_trace_flavor_stable i.1 i.2 n _ ih

theorem cyclic_in_trace(n:ℕ)(p:Three)(P:p∈actualTraceSpace n):cyclicFlavor p≤actualTraceSpace n:=by
  unfold cyclicFlavor
  apply Submodule.span_le.mpr
  rintro v ⟨w,rfl⟩
  exact actual_flavor_word_trace n p P w

theorem cyclic_flavor_stable(a b:Fin 3)(p v:Three)(V:v∈cyclicFlavor p):
    flavorE a b v∈cyclicFlavor p:=by
  change v∈Submodule.span ℂ {x|∃w:List (Fin 3×Fin 3),x=applyFlavorWord w p} at V
  induction V using Submodule.span_induction with
  |mem x X=>
    rcases X with ⟨w,rfl⟩
    exact Submodule.subset_span ⟨(a,b)::w,rfl⟩
  |zero=>simp [flavorE]
  |add x y _ _ X Y=>rw [flavorE_add];exact (cyclicFlavor p).add_mem X Y
  |smul c x _ X=>
    change Eop a b (c • x)∈_
    rw [map_smul,Eop_apply]
    exact (cyclicFlavor p).smul_mem c X

lemma flavor_word_eigen (p:Three)(z:ℂ)(P:orderedPairH p=z • p)(w:List (Fin 3×Fin 3)):
    orderedPairH (applyFlavorWord w p)=z • applyFlavorWord w p:=by
  induction w with
  |nil=>exact P
  |cons i w ih=>
    change orderedPairH (flavorE i.1 i.2 (applyFlavorWord w p))=_
    rw [←actual_flavor_H_comm,ih]
    exact (Eop i.1 i.2).map_smul z (applyFlavorWord w p)

def energyKernel(z:ℂ):Submodule ℂ Three:=LinearMap.ker (Hop-z • (LinearMap.id:Module.End ℂ Three))

lemma energyKernel_read(z:ℂ)(v:Three):v∈energyKernel z↔orderedPairH v=z • v:=by
  simp only [energyKernel,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,Hop_apply,sub_eq_zero]

theorem cyclic_eigen(p:Three)(z:ℂ)(P:orderedPairH p=z • p)(v:Three)(V:v∈cyclicFlavor p):
    orderedPairH v=z • v:=by
  have H:cyclicFlavor p≤energyKernel z:=by
    unfold cyclicFlavor
    apply Submodule.span_le.mpr
    rintro x ⟨w,rfl⟩
    exact (energyKernel_read z _).mpr (flavor_word_eigen p z P w)
  exact (energyKernel_read z v).mp (H V)

def towerModule(a b c:ℕ):Submodule ℂ Three:=cyclicFlavor (highestState a b c)

theorem tower_module_trace(a b c:ℕ):
    towerModule a b c≤actualTraceSpace (2*a+4*b+3*c):=
  cyclic_in_trace _ _ (true_highest_trace a b c)

theorem actual_tower_module_energy(a b c:ℕ)(v:Three)(V:v∈towerModule a b c):
    orderedPairH v=(towerEnergy a b c:ℂ) • v:=by
  apply cyclic_eigen (p:=highestState a b c) _ _ _ V
  rw [actual_highest_energy _ _ (true_highest a b c),true_highest_energy,
    Algebra.smul_def,MvPolynomial.algebraMap_eq]

theorem physical_tower_module_energy(a b c:ℕ)(v:Three)(V:v∈towerModule a b c):
    HolomorphicFterm.H (pauliEmbed v)=C (towerEnergy a b c:ℂ)*pauliEmbed v:=by
  rw [physical_SU2_H_on_actual_state,←actual_flavor_casimir,actual_tower_module_energy a b c v V]
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,embed_C]

#print axioms cyclic_flavor_stable
#print axioms tower_module_trace
#print axioms physical_tower_module_energy
end AdS5CFT4.SUSY.SU2Holomorphic
