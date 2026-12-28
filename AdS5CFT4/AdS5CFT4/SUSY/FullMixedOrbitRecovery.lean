import AdS5CFT4.SUSY.FullMixedStableRecovery
import AdS5CFT4.SUSY.FullMixedLabeledOrbit
/-! Actual projected color traces split into independent
flavor-decorated cycle graph sectors at stable rank.
Recovering each sector retains all graded signs and any
trace that vanishes, including odd automorphism cases.
No formal trace basis is postulated. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Equiv.Perm Finset
open scoped Classical BigOperators

/-! One generic recovery theorem for any selector read by actual
stable occupations; use it to specialize the labeled orbit without
a separate copy of the previous sign-sector argument. -/
def selectMask {K L N:ℕ}(P:(MMode K L N→ℕ)→Prop):Op K L N:=
  basisMask (fun o s=>P (basisCount o s))

def ReadSelector {K L N m:ℕ}(h:m+2≤N)
    (P:(MMode K L N→ℕ)→Prop)(Q:TraceTag K L m→Prop):Prop:=
  ∀(a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2)))(c:Fin (m+2)→Fin N),
    P (fun p=>(List.ofFn (colorWord a π c)).count p)↔stableColor h c∧Q (a,π)

lemma select_mask_word {K L N m:ℕ}(h:m+2≤N)(P:(MMode K L N→ℕ)→Prop)
    (Q:TraceTag K L m→Prop)(H:ReadSelector h P Q)
    (a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2)))(c:Fin (m+2)→Fin N):
    selectMask P (wordState (List.ofFn (colorWord a π c)))=
      if stableColor h c∧Q (a,π) then wordState (List.ofFn (colorWord a π c)) else 0:=by
  unfold selectMask
  rw [mask_word]
  simp only [H a π c]

theorem actual_selected_trace {K L N m:ℕ}(h:m+2≤N)(P:(MMode K L N→ℕ)→Prop)
    (Q:TraceTag K L m→Prop)(H:ReadSelector h P Q)
    (a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2))):
    selectMask P (offDiag (suPermTrace (N:=N) a π))=
      if (∀i,π i≠i)∧Q (a,π) then
        ∑τ:Equiv.Perm (Fin (m+2)),wordState (List.ofFn (colorWord a π (fixedColors h τ))) else 0:=by
  rw [off_su_trace,map_sum]
  simp_rw [apply_ite,map_zero,select_mask_word h P Q H]
  by_cases D:(∀i,π i≠i)∧Q (a,π)
  · rw [if_pos D,←stable_sum h (fun c:Fin (m+2)→Fin N=>wordState (List.ofFn (colorWord a π c)))]
    apply sum_congr rfl
    intro c _
    by_cases C:stableColor h c
    · obtain ⟨τ,rfl⟩:=C
      have T:cleanGraph π (fixedColors h τ):=(fixed_clean h π τ).mpr D.1
      simp [T,D.2,stableColor]
    · simp [C]
  · rw [if_neg D]
    apply sum_eq_zero
    intro c _
    by_cases C:stableColor h c
    · obtain ⟨τ,rfl⟩:=C
      by_cases D0:∀i,π i≠i
      · have B:¬Q (a,π):=fun E=>D ⟨D0,E⟩
        simp [B]
      · have T:¬cleanGraph π (fixedColors h τ):=fun E=>D0 ((fixed_clean h π τ).mp E)
        simp [T]
    · simp [C]

theorem recovered_selected_trace {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)
    (P:(MMode K L N→ℕ)→Prop)(Q:TraceTag K L m→Prop)(H:ReadSelector h P Q)(a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2))):
    recover (m:=m+2) hm (selectMask P (offDiag (suPermTrace (N:=N) a π)))=
      if Q (a,π) then (Fintype.card (Equiv.Perm (Fin (m+2))):ℂ) • suPermTrace (N:=M) a π else 0:=by
  rw [actual_selected_trace h P Q H]
  by_cases D0:∀i,π i≠i
  · by_cases D1:Q (a,π)
    · rw [if_pos ⟨D0,D1⟩,if_pos D1,map_sum]
      simp only [recover_word h hm,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
    · simp [D1]
  · have Z:suPermTrace (N:=M) a π=0:=by
      obtain ⟨i,I⟩:∃i,π i=i:=by simpa using D0
      exact fixed_cycle_zero hm a π i I
    simp [D0,Z]

def selectPart {K L m:ℕ}(Q:TraceTag K L m→Prop):Module.End ℂ (TraceCoord K L m):=
  Finsupp.linearCombination ℂ (fun t:TraceTag K L m=>if Q t then tagVector t.1 t.2 else 0)

lemma selectPart_single {K L m:ℕ}(Q:TraceTag K L m→Prop)(t:TraceTag K L m)(z:ℂ):
    selectPart Q (Finsupp.single t z)=if Q t then Finsupp.single t z else 0:=by
  unfold selectPart
  rw [Finsupp.linearCombination_single]
  by_cases H:Q t <;>simp [H,tagVector,Finsupp.smul_single]

theorem selector_recovery_map {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)
    (P:(MMode K L N→ℕ)→Prop)(Q:TraceTag K L m→Prop)(H:ReadSelector h P Q):
    (recover (K:=K) (L:=L) (m:=m+2) hm).comp ((selectMask P).comp
      (offDiag.comp (traceSynthesis (N:=N) (m:=m))))=
      (Fintype.card (Equiv.Perm (Fin (m+2))):ℂ) •
        ((traceSynthesis (N:=M) (m:=m)).comp (selectPart Q)):=by
  apply Finsupp.lhom_ext
  intro t z
  have E:Finsupp.single t z=z • tagVector t.1 t.2:=by simp [tagVector,Finsupp.smul_single]
  have RN:traceSynthesis (N:=N) (Finsupp.single t z)=z • suPermTrace t.1 t.2:=by
    rw [E,map_smul,tagSynthesis]
  have RM:traceSynthesis (N:=M) (Finsupp.single t z)=z • suPermTrace t.1 t.2:=by
    rw [E,map_smul,tagSynthesis]
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,selectPart_single]
  rw [RN,map_smul,map_smul,map_smul,recovered_selected_trace h hm P Q H]
  by_cases W:Q t
  · rw [if_pos W,if_pos W,RM,smul_comm]
  · rw [if_neg W,if_neg W,map_zero,smul_zero,smul_zero]

theorem stable_selected_relation {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)
    (P:(MMode K L N→ℕ)→Prop)(Q:TraceTag K L m→Prop)(S:ReadSelector h P Q)(v:TraceCoord K L m)
    (H:traceSynthesis (N:=N) v=0):traceSynthesis (N:=M) (selectPart Q v)=0:=by
  have T:=LinearMap.congr_fun (selector_recovery_map h hm P Q S) v
  change recover (m:=m+2) hm (selectMask P (offDiag (traceSynthesis (N:=N) v)))=
    (Fintype.card (Equiv.Perm (Fin (m+2))):ℂ) • traceSynthesis (N:=M) (selectPart Q v) at T
  rw [H,map_zero,map_zero,map_zero] at T
  have A:(Fintype.card (Equiv.Perm (Fin (m+2))):ℂ)≠0:=by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  exact (smul_eq_zero.mp T.symm).resolve_left A

def orbitPart {K L m:ℕ}(b:Fin (m+2)→Label K L)(ρ:Equiv.Perm (Fin (m+2))):
    Module.End ℂ (TraceCoord K L m):=selectPart (fun t=>labelOrbit t.1 b t.2 ρ)
theorem stable_orbit_relation {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)
    (b:Fin (m+2)→Label K L)(ρ:Equiv.Perm (Fin (m+2)))(v:TraceCoord K L m)
    (H:traceSynthesis (N:=N) v=0):traceSynthesis (N:=M) (orbitPart b ρ v)=0:=
  stable_selected_relation h hm (orbitSlice h b ρ) (fun t=>labelOrbit t.1 b t.2 ρ) (by intro a π c;exact orbitSlice_word h b ρ a π c) v H

#print axioms actual_selected_trace
#print axioms stable_selected_relation
#print axioms stable_orbit_relation
end AdS5CFT4.SUSY.FullMixed
