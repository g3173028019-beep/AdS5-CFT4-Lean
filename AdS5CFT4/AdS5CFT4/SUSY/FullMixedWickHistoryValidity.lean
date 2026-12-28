import AdS5CFT4.SUSY.FullMixedOrderedWick

/-! Actual matching ledger invariants. Every original
annihilation consumes precisely one surviving creator, the
total number of used slots is measured, and all completed
pairs obey any prescribed relation between left annihilator
and right creator tags. In particular ordered normal blocks
cannot produce same-block self contractions. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def validOrder (R:ℕ→ℕ→Prop) {K L N:ℕ}(w:List (WickToken K L N)):Prop:=
  w.Pairwise (fun x y=>x.1=false→y.1=true→R x.2.1 y.2.1)

theorem history_invariants {K L N:ℕ}(R:ℕ→ℕ→Prop)
    (w:List (WickToken K L N))(hW:validOrder R w)
    (H:WickHistory K L N)(hH:H∈wickHistories w):
    (∀r∈H.pending,(true,r)∈w) ∧
    (∀q∈H.pairs,R q.1 q.2) ∧
    H.pending.length+2*H.pairs.length=w.length:=by
  induction w generalizing H with
  | nil=>
    simp only [wickHistories,List.mem_singleton] at hH
    subst H
    simp [initHistory]
  | cons x xs IH=>
    obtain ⟨hx,hxs⟩:=List.pairwise_cons.mp hW
    simp only [wickHistories,List.mem_flatMap] at hH
    obtain ⟨G,hG,hS⟩:=hH
    obtain ⟨P,Q,L⟩:=IH hxs G hG
    cases B:x.1 with
    | true=>
      simp only [wickStep,B,if_true,List.mem_singleton] at hS
      subst H
      refine ⟨?_,Q,?_⟩
      · intro r hr
        change r∈x.2::G.pending at hr
        rcases List.mem_cons.mp hr with E|E
        · subst r
          have A:(true,x.2)=x:=Prod.ext B.symm rfl
          exact List.mem_cons.mpr (Or.inl A)
        · exact List.mem_cons.mpr (Or.inr (P r E))
      · change (x.2::G.pending).length+2*G.pairs.length=(x::xs).length
        simp only [List.length_cons]
        omega
    | false=>
      simp only [wickStep,B,Bool.false_eq_true,ite_false,List.mem_map] at hS
      obtain ⟨c,hc,rfl⟩:=hS
      obtain ⟨u,v,r,W,T,V,Z⟩:=partialCuts_position x.2.2 G.pending c hc
      refine ⟨?_,?_,?_⟩
      · intro s hs
        apply List.mem_cons.mpr
        right
        apply P
        rw [W]
        change s∈c.2.2 at hs
        rw [V] at hs
        rcases List.mem_append.mp hs with hu|hv
        · exact List.mem_append.mpr (Or.inl hu)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hv)))
      · intro q hq
        change q∈(x.2.1,c.2.1)::G.pairs at hq
        rcases List.mem_cons.mp hq with E|E
        · subst q
          change R x.2.1 c.2.1
          rw [T]
          have hr:r∈G.pending:=by rw [W];simp
          exact hx (true,r) (P r hr) B rfl
        · exact Q q E
      · change c.2.2.length+2*((x.2.1,c.2.1)::G.pairs).length=(x::xs).length
        have CL:=partialCuts_residual_length x.2.2 G.pending c hc
        simp only [List.length_cons]
        omega

theorem complete_history_pairs {K L N:ℕ}(R:ℕ→ℕ→Prop)
    (w:List (WickToken K L N))(hW:validOrder R w)
    (H:WickHistory K L N)(hH:H∈wickHistories w)(E:H.pending=[]):
    (∀q∈H.pairs,R q.1 q.2)∧2*H.pairs.length=w.length:=by
  obtain ⟨_,Q,L⟩:=history_invariants R w hW H hH
  exact ⟨Q,by simpa [E] using L⟩

#print axioms history_invariants
#print axioms complete_history_pairs
end AdS5CFT4.SUSY.FullMixed
