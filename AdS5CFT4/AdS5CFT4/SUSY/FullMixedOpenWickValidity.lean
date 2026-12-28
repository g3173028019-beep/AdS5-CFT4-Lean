import AdS5CFT4.SUSY.FullMixedOpenWick
import AdS5CFT4.SUSY.FullMixedWickHistoryValidity

/-! In an open operator OPE, a surviving creation and
surviving annihilation each consume their real original
slot, while a contraction consumes two. The contraction
part of every open normal-order route obeys the imposed
strictly directed external-block rule. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical

theorem open_history_invariants {K L N:ℕ}(R:ℕ→ℕ→Prop)
    (w:List (WickToken K L N))(hW:validOrder R w)
    (H:OpenWickHistory K L N)(hH:H∈openHistories w):
    (∀r∈H.creators,(true,r)∈w) ∧
    (∀r∈H.removers,(false,r)∈w) ∧
    (∀q∈H.matched,R q.1 q.2) ∧
    H.creators.length+H.removers.length+2*H.matched.length=w.length:=by
  induction w generalizing H with
  | nil=>
    simp only [openHistories,List.mem_singleton] at hH
    subst H;simp
  | cons x xs IH=>
    obtain ⟨hx,hxs⟩:=List.pairwise_cons.mp hW
    simp only [openHistories,List.mem_flatMap] at hH
    obtain ⟨G,hG,hS⟩:=hH
    obtain ⟨P,M,Q,L⟩:=IH hxs G hG
    cases B:x.1 with
    | true=>
      simp only [openStep,B,if_true,List.mem_singleton] at hS
      subst H
      refine ⟨?_,fun r hr=>List.mem_cons.mpr (Or.inr (M r hr)),Q,?_⟩
      · intro r hr
        change r∈x.2::G.creators at hr
        rcases List.mem_cons.mp hr with E|E
        · subst r
          exact List.mem_cons.mpr (Or.inl (Prod.ext B.symm rfl))
        · exact List.mem_cons.mpr (Or.inr (P r E))
      · change (x.2::G.creators).length+G.removers.length+2*G.matched.length=(x::xs).length
        simp only [List.length_cons]
        omega
    | false=>
      simp only [openStep,B,Bool.false_eq_true,ite_false,List.mem_append,List.mem_map,
        List.mem_singleton] at hS
      rcases hS with ⟨c,hc,rfl⟩|E
      · obtain ⟨u,v,r,W,T,V,Z⟩:=partialCuts_position x.2.2 G.creators c hc
        refine ⟨?_,fun r hr=>List.mem_cons.mpr (Or.inr (M r hr)),?_,?_⟩
        · intro s hs
          apply List.mem_cons.mpr
          right;apply P
          rw [W]
          change s∈c.2.2 at hs
          rw [V] at hs
          rcases List.mem_append.mp hs with hu|hv
          · exact List.mem_append.mpr (Or.inl hu)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hv)))
        · intro q hq
          change q∈(x.2.1,c.2.1)::G.matched at hq
          rcases List.mem_cons.mp hq with E|E
          · subst q
            change R x.2.1 c.2.1
            rw [T]
            have hr:r∈G.creators:=by rw [W];simp
            exact hx (true,r) (P r hr) B rfl
          · exact Q q E
        · change c.2.2.length+G.removers.length+2*((x.2.1,c.2.1)::G.matched).length=(x::xs).length
          have CL:=partialCuts_residual_length x.2.2 G.creators c hc
          simp only [List.length_cons]
          omega
      · subst H
        refine ⟨fun r hr=>List.mem_cons.mpr (Or.inr (P r hr)),?_,Q,?_⟩
        · intro r hr
          change r∈x.2::G.removers at hr
          rcases List.mem_cons.mp hr with E|E
          · subst r
            exact List.mem_cons.mpr (Or.inl (Prod.ext B.symm rfl))
          · exact List.mem_cons.mpr (Or.inr (M r E))
        · change G.creators.length+(x.2::G.removers).length+2*G.matched.length=(x::xs).length
          simp only [List.length_cons]
          omega

#print axioms open_history_invariants
end AdS5CFT4.SUSY.FullMixed
