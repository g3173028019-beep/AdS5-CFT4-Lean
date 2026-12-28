import AdS5CFT4.Protected.ThreeScalarWickLayout
/-! All eight literal flavor-preserving Wick permutations, using
independent two-slot swaps. No planar or distinct-color restriction. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Finset
open scoped Classical

def flavorSlots:Fin 3×Bool≃Fin 6:=paired 0
lemma flavor_slot(s:Fin 3×Bool):flavor (flavorSlots s)=s.1:=by
 exact pair_layout 0 s

def flip (b c:Bool):Bool:=if b then !c else c
def swapPairs(b:Fin 3→Bool):Equiv.Perm (Fin 3×Bool) where
 toFun s:=(s.1,flip (b s.1) s.2)
 invFun s:=(s.1,flip (b s.1) s.2)
 left_inv:=by rintro ⟨i,c⟩;cases h:b i <;>cases c <;>simp [flip,h]
 right_inv:=by rintro ⟨i,c⟩;cases h:b i <;>cases c <;>simp [flip,h]
def sewingPerm(b:Fin 3→Bool):Equiv.Perm (Fin 6):=flavorSlots.symm.trans ((swapPairs b).trans flavorSlots)

lemma sewing_slot(b:Fin 3→Bool)(s:Fin 3×Bool):
 sewingPerm b (flavorSlots s)=flavorSlots (s.1,flip (b s.1) s.2):=by
 simp [sewingPerm,swapPairs]
lemma flavor_preserved(b:Fin 3→Bool):flavor∘sewingPerm b=flavor:=by
 funext i;obtain ⟨s,rfl⟩:=flavorSlots.surjective i
 change flavor (sewingPerm b (flavorSlots s))=_
 rw [sewing_slot,flavor_slot,flavor_slot]

lemma flip_false(b:Bool):flip b false=b:=by cases b <;>rfl

lemma sewing_inj:Function.Injective sewingPerm:=by
 intro b c H
 funext i
 have E:=congrArg (fun f:Equiv.Perm (Fin 6)=>f (flavorSlots (i,false))) H
 rw [sewing_slot,sewing_slot] at E
 have F:=congrArg Prod.snd (flavorSlots.injective E)
 simpa [flip_false] using F

lemma all_preserving(p:Equiv.Perm (Fin 6))(hp:flavor∘p=flavor):
 ∃b,p=sewingPerm b:=by
 let q:Equiv.Perm (Fin 3×Bool):=flavorSlots.trans (p.trans flavorSlots.symm)
 have first(s:Fin 3×Bool):(q s).1=s.1:=by
   have E:=flavor_slot (q s)
   change flavor (flavorSlots (flavorSlots.symm (p (flavorSlots s))))=_ at E
   rw [Equiv.apply_symm_apply] at E
   rw [←E]
   exact (congrFun hp (flavorSlots s)).trans (flavor_slot s)
 let b:Fin 3→Bool:=fun i=>(q (i,false)).2
 have left(i:Fin 3):q (i,false)=(i,b i):=by exact Prod.ext (first _) rfl
 have right(i:Fin 3):q (i,true)=(i,!(b i)):=by
   refine Prod.ext (show (q (i,true)).1=i from first (i,true)) ?_
   dsimp
   have ne:(q (i,true)).2≠b i:=by
     intro E
     apply Bool.noConfusion (congrArg Prod.snd (q.injective (show q (i,true)=q (i,false) from
       Prod.ext ((first (i,true)).trans (first (i,false)).symm) E)))
   cases h:b i <;>cases h':(q (i,true)).2 <;>simp_all
 refine ⟨b,?_⟩
 apply Equiv.ext
 intro j
 obtain ⟨⟨i,c⟩,rfl⟩:=flavorSlots.surjective j
 rw [sewing_slot]
 apply flavorSlots.symm.injective
 change q (i,c)=_
 rw [Equiv.symm_apply_apply]
 cases c
 · rw [left,flip_false]
 · rw [right]
   cases b i <;>rfl

def sewEquiv:(Fin 3→Bool)≃{p:Equiv.Perm (Fin 6)//flavor∘p=flavor}:=
 Equiv.ofBijective (fun b=>⟨sewingPerm b,flavor_preserved b⟩) ⟨
 fun b c h=>sewing_inj (congrArg Subtype.val h),by
  intro p;obtain ⟨b,h⟩:=all_preserving p.val p.property
  exact ⟨b,Subtype.ext h.symm⟩⟩

theorem actual_sew{d:ℕ}(p q:Fin 5)(u v:Fin 3→Fin d):
 FlavorWick.sew (label p u) (label q v)=
 ∑b:Fin 3→Bool,if label p u∘sewingPerm b=label q v then (1:ℕ) else 0:=by
 calc
  FlavorWick.sew (label p u) (label q v) =
    (∑r:Equiv.Perm (Fin 6),if flavor∘r=flavor then
       (if label p u∘r=label q v then 1 else 0) else 0) :=by
    unfold FlavorWick.sew
    apply sum_congr rfl
    intro r _
    by_cases H:label p u∘r=label q v
    · have E:flavor∘r=flavor:=funext fun i=>congrArg Prod.fst (congrFun H i)
      simp [H,E]
    · simp [H]
  _=(∑r:{r:Equiv.Perm (Fin 6)//flavor∘r=flavor},if label p u∘r.val=label q v then 1 else 0):=by
    rw [←sum_filter,←sum_subtype_eq_sum_filter,subtype_univ]
  _=_:=by rw [←Equiv.sum_comp sewEquiv];rfl

#print axioms all_preserving
#print axioms actual_sew
end AdS5CFT4.Protected.ThreeScalarGram
