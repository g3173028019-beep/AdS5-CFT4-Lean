import AdS5CFT4.SUSY.FullMixedLabeledOrbit
import AdS5CFT4.SUSY.FullMixedInventoryLine
import AdS5CFT4.SUSY.FullMixedStableRecovery
/-! One fixed clean inventory reads every tag in the same
labeled graph orbit. Its image is an actual Fock line, and
summing all target color assignments (including collisions
and traceless projections) recovers the entire physical
trace up to the positive number of matching embeddings.
Thus every labeled stable orbit has dimension at most one
at ANY target rank, not merely a formal necklace span. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Equiv.Perm Finset
open scoped Classical BigOperators

def fixedInventory {K L N m:ℕ}(h:m≤N)(b:Fin m→Label K L)(ρ:Equiv.Perm (Fin m)):
    MMode K L N→ℕ:=fun p=>(List.ofFn (colorWord b ρ (fixedColors h 1))).count p

def matchingInventory {K L N m:ℕ}(h:m≤N)(b:Fin m→Label K L)(ρ:Equiv.Perm (Fin m))
    (a:Fin m→Label K L)(π:Equiv.Perm (Fin m))(c:Fin m→Fin N):Prop:=
  (fun p=>(List.ofFn (colorWord a π c)).count p)=fixedInventory h b ρ

lemma matching_stable {K L N m:ℕ}(h:m≤N)(b:Fin m→Label K L)(ρ:Equiv.Perm (Fin m))
    (a:Fin m→Label K L)(π:Equiv.Perm (Fin m))(c:Fin m→Fin N)
    (E:matchingInventory h b ρ a π c):stableColor h c:=by
  obtain ⟨τ,A,B,C⟩:=labeled_graph_match a b π ρ c
    (fixedColors h 1) (fixed_injective h 1) (congrFun E)
  exact ⟨τ,by rw [B];rfl⟩

lemma orbit_has_match {K L N m:ℕ}(h:m≤N)(b:Fin m→Label K L)(ρ:Equiv.Perm (Fin m))
    (a:Fin m→Label K L)(π:Equiv.Perm (Fin m))(E:labelOrbit a b π ρ):
    ∃τ:Equiv.Perm (Fin m),matchingInventory h b ρ a π (fixedColors h τ):=by
  obtain ⟨τ,rfl,rfl⟩:=E
  refine ⟨τ,funext ?_⟩
  intro p
  have T:fixedColors h τ=fixedColors h 1∘τ:=by rfl
  rw [T]
  exact graph_relabel_count b ρ τ _ p

def matchSet {K L N m:ℕ}(h:m≤N)(b:Fin m→Label K L)(ρ:Equiv.Perm (Fin m))
    (a:Fin m→Label K L)(π:Equiv.Perm (Fin m)):Finset (Equiv.Perm (Fin m)):=
  univ.filter (fun τ=>matchingInventory h b ρ a π (fixedColors h τ))

theorem read_fixed_inventory {K L N m:ℕ}(h:m+2≤N)(b:Fin (m+2)→Label K L)(ρ:Equiv.Perm (Fin (m+2)))
    (a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2)))(D:∀i,π i≠i):
    inventoryMask (fixedInventory h b ρ) (offDiag (suPermTrace (N:=N) a π))=
      ∑τ∈matchSet h b ρ a π,wordState (List.ofFn (colorWord a π (fixedColors h τ))) :=by
  rw [off_su_trace,map_sum,matchSet,sum_filter]
  simp_rw [apply_ite,map_zero,inventory_word]
  rw [←stable_sum h (fun c=>if matchingInventory h b ρ a π c then wordState (List.ofFn (colorWord a π c)) else 0)]
  apply sum_congr rfl
  intro c _
  by_cases C:stableColor h c
  · obtain ⟨τ,rfl⟩:=C
    have T:cleanGraph π (fixedColors h τ):=(fixed_clean h π τ).mpr D
    simp [T,matchingInventory,stableColor]
  · have B:¬matchingInventory h b ρ a π c:=fun E=>C (matching_stable _ _ _ _ _ _ E)
    simp [C,matchingInventory] at B ⊢
    simp [B]

theorem recover_fixed_inventory {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)
    (b:Fin (m+2)→Label K L)(ρ:Equiv.Perm (Fin (m+2)))(a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2)))
    (D:∀i,π i≠i):
    recover (m:=m+2) hm (inventoryMask (fixedInventory h b ρ) (offDiag (suPermTrace (N:=N) a π)))=
      ((matchSet h b ρ a π).card:ℂ) • suPermTrace (N:=M) a π:=by
  rw [read_fixed_inventory h b ρ a π D,map_sum]
  simp only [recover_word h hm,sum_const,Nat.cast_smul_eq_nsmul]

theorem orbit_actual_line {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)
    (b:Fin (m+2)→Label K L)(ρ:Equiv.Perm (Fin (m+2))):
    ∃u:Mix K L M,∀(a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2))),
      labelOrbit a b π ρ→∃c:ℂ,suPermTrace (N:=M) a π=c • u:=by
  obtain ⟨u,L⟩:=inventory_sum_line (fixedInventory h b ρ)
  refine ⟨recover (m:=m+2) hm u,fun a π O=>?_⟩
  by_cases D:∀i,π i≠i
  · obtain ⟨τ,T⟩:=orbit_has_match h b ρ a π O
    have CP:0<(matchSet h b ρ a π).card:=Finset.card_pos.mpr ⟨τ,by simp [matchSet,T]⟩
    have CN:((matchSet h b ρ a π).card:ℂ)≠0:=by exact_mod_cast CP.ne'
    have R:∃c:ℂ,inventoryMask (fixedInventory h b ρ) (offDiag (suPermTrace (N:=N) a π))=c • u:=by
      rw [off_su_trace,←sum_filter]
      exact L _ _
    obtain ⟨c,R⟩:=R
    have E:=congrArg (recover (m:=m+2) hm) R
    rw [recover_fixed_inventory h hm b ρ a π D,map_smul] at E
    refine ⟨((matchSet h b ρ a π).card:ℂ)⁻¹*c,?_⟩
    calc
      _=((matchSet h b ρ a π).card:ℂ)⁻¹ • (((matchSet h b ρ a π).card:ℂ) • suPermTrace (N:=M) a π):=by
        rw [smul_smul,inv_mul_cancel₀ CN,one_smul]
      _=_:=by rw [E,smul_smul]
  · obtain ⟨i,I⟩:∃i,π i=i:=by simpa using D
    exact ⟨0,by rw [fixed_cycle_zero hm a π i I,zero_smul]⟩

#print axioms read_fixed_inventory
#print axioms recover_fixed_inventory
#print axioms orbit_actual_line
end AdS5CFT4.SUSY.FullMixed
