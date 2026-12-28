import AdS5CFT4.Protected.FiniteColorPlanarIncoming
import AdS5CFT4.Protected.FiniteColorPlanarBosonSource
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators
abbrev ScalarMark(m:ℕ):=Fin (m+2)×Fin (m+1)
def scalarMarkPair {m:ℕ}(rev:Bool)(e:ScalarMark m):Fin (m+2)×Fin (m+2):=
 if rev then (secondSlot e.1 e.2,e.1) else (e.1,secondSlot e.1 e.2)
lemma scalar_mark_pair_injective {m:ℕ}(rev:Bool):Function.Injective (@scalarMarkPair m rev):=by
 intro e f h
 rcases e with ⟨r,j⟩;rcases f with ⟨s,k⟩
 cases rev with
 | false=>
   change (r,secondSlot r j)=(s,secondSlot s k) at h
   obtain ⟨R,J⟩:=Prod.mk.inj h;subst s
   exact Prod.ext rfl (Fin.succAbove_right_injective J)
 | true=>
   change (secondSlot r j,r)=(secondSlot s k,s) at h
   obtain ⟨J,R⟩:=Prod.mk.inj h;subst s
   exact Prod.ext rfl (Fin.succAbove_right_injective J)
def scalarMarkStep {m:ℕ}(rev flip:Bool)(p:PN (m+2))(e:ScalarMark m):PN (m+2):=
 let t:=scalarMarkPair rev e
 if flip then conjugatedJoin p t.1 t.2 else joinTarget p t.1 t.2
abbrev ScalarMarkedIncoming {m:ℕ}(q:PN (m+2))(rev flip:Bool):= {x:PN (m+2)×ScalarMark m // scalarMarkStep rev flip x.1 x.2=q}
def scalarDirectKey {m:ℕ}{q:PN (m+2)}(rev:Bool)(x:ScalarMarkedIncoming q rev false):DirectIncoming q:=
 ⟨(x.val.1,scalarMarkPair rev x.val.2),x.property⟩
def scalarConjKey {m:ℕ}{q:PN (m+2)}(rev:Bool)(x:ScalarMarkedIncoming q rev true):ConjIncoming q:=
 ⟨(x.val.1,scalarMarkPair rev x.val.2),x.property⟩
lemma scalar_direct_key_inj {m:ℕ}(q:PN (m+2))(rev:Bool):Function.Injective (@scalarDirectKey m q rev):=by
 intro x y h
 apply Subtype.ext
 have E:=congrArg Subtype.val h
 change (x.val.1,scalarMarkPair rev x.val.2)=(y.val.1,scalarMarkPair rev y.val.2) at E
 obtain ⟨A,B⟩:=Prod.mk.inj E; exact Prod.ext A (scalar_mark_pair_injective rev B)
lemma scalar_conj_key_inj {m:ℕ}(q:PN (m+2))(rev:Bool):Function.Injective (@scalarConjKey m q rev):=by
 intro x y h
 apply Subtype.ext
 have E:=congrArg Subtype.val h
 change (x.val.1,scalarMarkPair rev x.val.2)=(y.val.1,scalarMarkPair rev y.val.2) at E
 obtain ⟨A,B⟩:=Prod.mk.inj E; exact Prod.ext A (scalar_mark_pair_injective rev B)
theorem actual_marked_incoming_bound {m:ℕ}(q:PN (m+2))(rev flip:Bool):Fintype.card (ScalarMarkedIncoming q rev flip)≤(m+2)*(m+2):=by
 cases flip with
 |false=>exact (Fintype.card_le_of_injective (@scalarDirectKey m q rev) (scalar_direct_key_inj q rev)).trans (actual_incoming_join_bound q)
 |true=>exact (Fintype.card_le_of_injective (@scalarConjKey m q rev) (scalar_conj_key_inj q rev)).trans (actual_incoming_conj_bound q)
def scalarMarkedCount {m:ℕ}(rev flip:Bool)(q p:PN (m+2)):ℕ:=∑e:ScalarMark m,if scalarMarkStep rev flip p e=q then 1 else 0
theorem actual_marked_count_row {m:ℕ}(q:PN (m+2))(rev flip:Bool):(∑p:PN (m+2),scalarMarkedCount rev flip q p)≤(m+2)*(m+2):=by
 have E:(∑p:PN (m+2),scalarMarkedCount rev flip q p)=Fintype.card (ScalarMarkedIncoming q rev flip):=by
   unfold scalarMarkedCount
   calc _=(∑x:PN (m+2)×ScalarMark m,if scalarMarkStep rev flip x.1 x.2=q then (1:ℕ) else 0):=(Fintype.sum_prod_type (fun x:PN (m+2)×ScalarMark m=>if scalarMarkStep rev flip x.1 x.2=q then (1:ℕ) else 0)).symm
        _=_:=by simp [ScalarMarkedIncoming,Fintype.card_subtype]
 rw [E];exact actual_marked_incoming_bound q rev flip
theorem actual_marked_count_col {m:ℕ}(p:PN (m+2))(rev flip:Bool):(∑q:PN (m+2),scalarMarkedCount rev flip q p)≤(m+2)*(m+2):=by
 calc _=(m+2)*(m+1):=by unfold scalarMarkedCount;rw [sum_comm];simp [ScalarMark]
      _≤_:=Nat.mul_le_mul_left _ (by omega)
#print axioms actual_marked_incoming_bound
#print axioms actual_marked_count_row
#print axioms actual_marked_count_col
end AdS5CFT4.SUSY.FullMixed
