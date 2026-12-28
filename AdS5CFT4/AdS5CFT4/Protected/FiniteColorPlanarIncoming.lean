import AdS5CFT4.SUSY.FullMixedColorRoutingGraph
import Mathlib.Data.Fintype.Card
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Equiv
open scoped Classical
abbrev PN (n:ℕ):= Equiv.Perm (Fin n)
lemma join_hits {n:ℕ}(p:PN n)(r s:Fin n): (joinTarget p r s) s=r:=by simp [joinTarget]
lemma join_recover {n:ℕ}(p:PN n)(r s:Fin n):p=Equiv.swap r (p s)*joinTarget p r s:=by
 change p=Equiv.swap r (p s)*(Equiv.swap r (p s)*p)
 rw [Equiv.swap_mul_self_mul]
def conjugatedJoin {n:ℕ}(p:PN n)(r s:Fin n):PN n:=Equiv.swap r s*joinTarget p r s*Equiv.swap r s
lemma conj_join_hits {n:ℕ}(p:PN n)(r s:Fin n):(conjugatedJoin p r s) r=s:=by simp [conjugatedJoin,Equiv.Perm.mul_apply,join_hits]
lemma conj_join_recover {n:ℕ}(p:PN n)(r s:Fin n):Equiv.swap r s*conjugatedJoin p r s*Equiv.swap r s=joinTarget p r s:=by
 simp [conjugatedJoin,mul_assoc]
abbrev DirectIncoming {n:ℕ}(q:PN n):= {x:PN n×Fin n×Fin n // joinTarget x.1 x.2.1 x.2.2=q}
abbrev ConjIncoming {n:ℕ}(q:PN n):= {x:PN n×Fin n×Fin n // conjugatedJoin x.1 x.2.1 x.2.2=q}
def directKey {n:ℕ}{q:PN n}(x:DirectIncoming q):Fin n×Fin n:=(x.val.2.2,x.val.1 x.val.2.2)
def conjKey {n:ℕ}{q:PN n}(x:ConjIncoming q):Fin n×Fin n:=(x.val.2.1,x.val.1 x.val.2.2)
lemma direct_key_injective {n:ℕ}(q:PN n):Function.Injective (@directKey n q):=by
 intro x y h
 apply Subtype.ext
 rcases x with ⟨⟨p,r,s⟩,hp⟩
 rcases y with ⟨⟨p',r',s'⟩,hp'⟩
 change (s,p s)=(s',p' s') at h
 change joinTarget p r s=q at hp
 change joinTarget p' r' s'=q at hp'
 obtain ⟨hs,ha⟩:=Prod.mk.inj h
 subst s'
 have R:r=r':=by
   have A:q s=r:=by rw [←hp];exact join_hits p r s
   have B:q s=r':=by rw [←hp'];exact join_hits p' r' s
   exact A.symm.trans B
 subst r'
 have A:=join_recover p r s
 have B:=join_recover p' r s
 rw [hp,ha] at A
 rw [hp'] at B
 exact congrArg (fun t:PN n=>(t,r,s)) (A.trans B.symm)
lemma conj_key_injective {n:ℕ}(q:PN n):Function.Injective (@conjKey n q):=by
 intro x y h
 apply Subtype.ext
 rcases x with ⟨⟨p,r,s⟩,hp⟩
 rcases y with ⟨⟨p',r',s'⟩,hp'⟩
 change (r,p s)=(r',p' s') at h
 change conjugatedJoin p r s=q at hp
 change conjugatedJoin p' r' s'=q at hp'
 obtain ⟨hr,ha⟩:=Prod.mk.inj h
 subst r'
 have S:s=s':=by
   have A:q r=s:=by rw [←hp];exact conj_join_hits p r s
   have B:q r=s':=by rw [←hp'];exact conj_join_hits p' r s'
   exact A.symm.trans B
 subst s'
 have X:=conj_join_recover p r s
 have Y:=conj_join_recover p' r s
 rw [hp] at X
 rw [hp'] at Y
 have J:joinTarget p r s=joinTarget p' r s:=X.symm.trans Y
 have A:=join_recover p r s
 have B:=join_recover p' r s
 rw [ha,J] at A
 exact congrArg (fun t:PN n=>(t,r,s)) (A.trans B.symm)
theorem actual_incoming_join_bound {n:ℕ}(q:PN n): Fintype.card (DirectIncoming q)≤n*n:=by
 simpa using Fintype.card_le_of_injective (@directKey n q) (direct_key_injective q)
theorem actual_incoming_conj_bound {n:ℕ}(q:PN n): Fintype.card (ConjIncoming q)≤n*n:=by
 simpa using Fintype.card_le_of_injective (@conjKey n q) (conj_key_injective q)
#print axioms actual_incoming_join_bound
#print axioms actual_incoming_conj_bound
end AdS5CFT4.SUSY.FullMixed
