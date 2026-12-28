import AdS5CFT4.Protected.ThreeScalarWickSewing
/-! Each antiword color is fixed by one end of the corresponding
edge. The second end leaves exactly three equality conditions
among the original three summed color labels. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Finset
open scoped Classical

def determined{d:ℕ}(p q:Fin 5)(b:Fin 3→Bool)(u:Fin 3→Fin d):Fin 3→Fin d:=
 fun e=>u (layout p (sewingPerm b (rep q e)))
def residual{d:ℕ}(p q:Fin 5)(b:Fin 3→Bool)(u:Fin 3→Fin d):Prop:=
 ∀ e:Fin 3,determined p q b u e=u (layout p (sewingPerm b (other q e)))

lemma rep_layout(q:Fin 5)(e:Fin 3):layout q (rep q e)=e:=pair_layout q (e,false)
lemma other_layout(q:Fin 5)(e:Fin 3):layout q (other q e)=e:=pair_layout q (e,true)

theorem actual_match_iff{d:ℕ}(p q:Fin 5)(b:Fin 3→Bool)(u v:Fin 3→Fin d):
 label p u∘sewingPerm b=label q v↔v=determined p q b u∧residual p q b u:=by
 constructor
 · intro H
   have E(i:Fin 6):u (layout p (sewingPerm b i))=v (layout q i):=congrArg Prod.snd (congrFun H i)
   have F:v=determined p q b u:=by
     funext e;have G:=E (rep q e);rw [rep_layout] at G;exact G.symm
   refine ⟨F,fun e=>?_⟩
   have G:=E (other q e);rw [other_layout,F] at G;exact G.symm
 · rintro ⟨rfl,H⟩
   funext i
   apply Prod.ext (congrFun (flavor_preserved b) i)
   obtain ⟨⟨e,c⟩,rfl⟩:=(paired q).surjective i
   cases c
   · change u (layout p (sewingPerm b (rep q e)))=determined p q b u (layout q (rep q e))
     rw [rep_layout];rfl
   · change u (layout p (sewingPerm b (other q e)))=determined p q b u (layout q (other q e))
     rw [other_layout];exact (H e).symm

theorem eliminate_color{d:ℕ}(p q:Fin 5)(b:Fin 3→Bool)(u:Fin 3→Fin d):
 (∑v:Fin 3→Fin d,if label p u∘sewingPerm b=label q v then (1:ℂ) else 0)=
 if residual p q b u then 1 else 0:=by
 simp_rw [actual_match_iff]
 by_cases H:residual p q b u <;>simp [H]

def switches:(Fin 3→Bool)≃(Bool×Bool×Bool) where
 toFun b:=(b 0,b 1,b 2)
 invFun c:=![c.1,c.2.1,c.2.2]
 left_inv:=by intro b;funext i;fin_cases i <;>rfl
 right_inv:=by rintro ⟨a,b,c⟩;rfl

lemma residual_three{d:ℕ}(p q:Fin 5)(b:Fin 3→Bool)(u:Fin 3→Fin d):
 residual p q b u↔
 (determined p q b u 0=u (layout p (sewingPerm b (other q 0))))∧
 (determined p q b u 1=u (layout p (sewingPerm b (other q 1))))∧
 (determined p q b u 2=u (layout p (sewingPerm b (other q 2)))):=by
 constructor
 · intro H;exact ⟨H 0,H 1,H 2⟩
 · intro H e;fin_cases e
   · exact H.1
   · exact H.2.1
   · exact H.2.2

/-- Explicit switch readout with no dependent proof reductions. -/
lemma switch_read(b:Fin 3→Bool)(i:Fin 6):
 sewingPerm b i=
 if b (flavor i) then (![1,0,3,2,5,4]:Fin 6→Fin 6) i else i:=by
 fin_cases i <;> simp [sewingPerm,flavorSlots,paired,swapPairs,flip,flavor,layout,rep,other] <;>
 split <;>simp_all

#print axioms actual_match_iff
#print axioms eliminate_color
#print axioms switch_read
end AdS5CFT4.Protected.ThreeScalarGram
