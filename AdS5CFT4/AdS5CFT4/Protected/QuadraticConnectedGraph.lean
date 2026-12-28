import AdS5CFT4.Protected.QuadraticConnectedWick
noncomputable section
namespace AdS5CFT4.Protected.QuadraticConnectedGraph
open AdS5CFT4.Protected.QuadraticConnectedWick Equiv.Perm
open scoped Classical
variable {V:Type*}
def flip : Equiv.Perm (V×Bool) := Function.Involutive.toPerm (fun x=>(x.1,!x.2)) (by intro x;cases x; simp)
@[simp] lemma flip_apply (x:V×Bool):flip x=(x.1,!x.2):=rfl
@[simp] lemma flip_twice (x:V×Bool):flip (flip x)=x:=by cases x;simp
theorem flip_free (x:V×Bool):flip x≠x:=by rintro H;exact Bool.not_ne_self x.2 (congrArg Prod.snd H)
@[simp] lemma flip_inv : (flip (V:=V))⁻¹=flip:=rfl
lemma inv_self (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p):p⁻¹=p:=by
 apply Equiv.ext;intro x;apply p.injective;change p (p.symm x)=p (p x);rw [Equiv.apply_symm_apply,hp x]

def turn(p:Equiv.Perm (V×Bool)):=flip*p
@[simp] lemma turn_apply (p:Equiv.Perm (V×Bool))(x:V×Bool):turn p x=flip (p x):=rfl
lemma turn_inv_apply (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(x:V×Bool):
 (turn p)⁻¹ x=p (flip x):=by simp [turn,mul_inv_rev,inv_self p hp,Equiv.Perm.mul_apply]
lemma flip_conj (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p):flip*turn p*flip⁻¹=(turn p)⁻¹:=by
 apply Equiv.ext;intro x;simp only [Equiv.Perm.mul_apply,flip_inv,turn_apply,flip_twice,turn_inv_apply p hp]
lemma reflect_pow (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(k:ℤ)(x:V×Bool):
 flip ((turn p^k) x)=(turn p^(-k)) (flip x):=by
 have J:flip*turn p^k*flip⁻¹=turn p^(-k):=by rw [←conj_zpow,flip_conj p hp,inv_zpow']
 have K:flip*turn p^k=turn p^(-k)*flip:=by
  calc _=(flip*turn p^k*flip⁻¹)*flip:=by group
       _=_:=by rw[J]
 simpa only [Equiv.Perm.mul_apply] using congrArg (fun q:Equiv.Perm (V×Bool)=>q x) K

theorem no_reflected_orbit (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(hfree:∀x,p x≠x)(x:V×Bool):
 ¬(turn p).SameCycle x (flip x):=by
 rintro ⟨k,hk⟩
 have J(j:ℤ):flip ((turn p^j) x)=(turn p^(k-j)) x:=by
  rw [reflect_pow p hp,←hk,←Equiv.Perm.mul_apply,←zpow_add,show -j+k=k-j by omega]
 obtain ⟨j,hj⟩|⟨j,hj⟩:=Int.even_or_odd k
 · have A:=J j;rw [show k-j=j by omega] at A
   exact flip_free _ A
 · have A:=J j;rw [show k-j=1+j by omega,zpow_one_add,Equiv.Perm.mul_apply,turn_apply] at A
   exact hfree _ (flip.injective A).symm

def Step (p:V×Bool→V×Bool)(x y:V×Bool):Prop:=y=p x∨y=flip x
def Connected (p:V×Bool→V×Bool)(r:V×Bool):Prop:=∀ x,Relation.ReflTransGen (Step p) r x
lemma covered (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p){r x:V×Bool}
 (hx:Relation.ReflTransGen (Step p) r x):
 (turn p).SameCycle r x∨(turn p).SameCycle r (flip x):=by
 induction hx with
 | refl => exact Or.inl (SameCycle.refl _ _)
 | @tail y z h E ih =>
   rcases E with rfl|rfl
   · rcases ih with L|R
     · right;change (turn p).SameCycle r (turn p y);exact L.apply_right
     · left
       have A:=R.symm_apply_right
       change (turn p).SameCycle r ((turn p)⁻¹ (flip y)) at A
       rwa [turn_inv_apply p hp,flip_twice] at A
   · rcases ih with L|R
     · right;simpa only [flip_twice] using L
     · exact Or.inl R
lemma orbit_unique (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(hfree:∀x,p x≠x){r x y:V×Bool}
 (hx:(turn p).SameCycle r x)(hy:(turn p).SameCycle r y)(H:x.1=y.1):x=y:=by
 rcases x with ⟨v,a⟩;rcases y with ⟨w,b⟩
 change v=w at H;subst w
 by_cases E:a=b
 · subst b;rfl
 · rw [other_bit b a (Ne.symm E)] at hy
   exact (no_reflected_orbit p hp hfree (v,a) (hx.symm.trans hy)).elim

def chosen (p:Equiv.Perm (V×Bool))(r:V×Bool)(v:V):V×Bool:=(v,if (turn p).SameCycle r (v,false) then false else true)
lemma chosen_good (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p){r:V×Bool}(hc:Connected p r)(v:V):
 (turn p).SameCycle r (chosen p r v):=by
 unfold chosen;split
 · assumption
 · rename_i H
   have A:=covered p hp (hc (v,false))
   simpa [flip_apply] using A.resolve_left H
lemma chosen_forward (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(hf:∀x,p x≠x){r:V×Bool}(hc:Connected p r)(v:V):
 chosen p r (turn p (chosen p r v)).1=turn p (chosen p r v):=
 orbit_unique p hp hf (chosen_good p hp hc _) (chosen_good p hp hc v).apply_right rfl
lemma chosen_backward (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(hf:∀x,p x≠x){r:V×Bool}(hc:Connected p r)(v:V):
 chosen p r ((turn p)⁻¹ (chosen p r v)).1=(turn p)⁻¹ (chosen p r v):=
 orbit_unique p hp hf (chosen_good p hp hc _) (chosen_good p hp hc v).symm_apply_right rfl

def recovered (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(hf:∀x,p x≠x){r:V×Bool}(hc:Connected p r):Equiv.Perm V where
 toFun v:=(turn p (chosen p r v)).1
 invFun v:=((turn p)⁻¹ (chosen p r v)).1
 left_inv v:=by
  change ((turn p)⁻¹ (chosen p r (turn p (chosen p r v)).1)).1=v
  rw [chosen_forward p hp hf hc];change ((turn p).symm (turn p (chosen p r v))).1=v;rw [Equiv.symm_apply_apply];rfl
 right_inv v:=by
  change (turn p (chosen p r ((turn p)⁻¹ (chosen p r v)).1)).1=v
  rw [chosen_backward p hp hf hc];change (turn p ((turn p).symm (chosen p r v))).1=v;rw [Equiv.apply_symm_apply];rfl
lemma transport_pow (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(hf:∀x,p x≠x){r:V×Bool}(hc:Connected p r)(v:V)(k:ℕ):
 chosen p r (((recovered p hp hf hc)^k) v)=((turn p)^k) (chosen p r v):=by
 induction k with
 | zero => simp
 | succ k ih =>
   simp only [pow_succ',Equiv.Perm.mul_apply]
   exact (chosen_forward p hp hf hc _).trans (congrArg (turn p) ih)

theorem recovered_full [Finite V] (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(hf:∀x,p x≠x){r:V×Bool}(hc:Connected p r):Full (recovered p hp hf hc):=by
 intro v w
 obtain ⟨k,hk⟩:=(chosen_good p hp hc v).symm.trans (chosen_good p hp hc w)
 have H:turn p^k ∈ Subgroup.zpowers (turn p):=⟨k,rfl⟩
 obtain ⟨j,hj⟩:=((isOfFinOrder_of_finite (turn p)).mem_powers_iff_mem_zpowers).mpr H
 have J:=transport_pow p hp hf hc v j
 change turn p^j=turn p^k at hj
 rw [hj,hk] at J
 exact ⟨j,congrArg Prod.fst J⟩

def labels (p:Equiv.Perm (V×Bool))(r:V×Bool)(v:V):Bool:=(chosen p r v).2
lemma root_label (p:Equiv.Perm (V×Bool))(v:V):labels p (v,false) v=false:=by simp [labels,chosen,SameCycle.refl]
theorem recovered_actual (p:Equiv.Perm (V×Bool))(hp:Function.Involutive p)(hf:∀x,p x≠x){r:V×Bool}(hc:Connected p r):
 partner (recovered p hp hf hc) (labels p r) = (p:V×Bool→V×Bool):=by
 funext x;rcases x with ⟨v,b⟩
 by_cases E:b=labels p r v
 · subst b;rw [outgoing]
   change flip (chosen p r (recovered p hp hf hc v))=p (chosen p r v)
   rw [show chosen p r (recovered p hp hf hc v)=turn p (chosen p r v) from chosen_forward p hp hf hc v]
   simp
 · rw [other_bit b (labels p r v) E,incoming]
   change chosen p r ((recovered p hp hf hc)⁻¹ v)=p (flip (chosen p r v))
   rw [show chosen p r ((recovered p hp hf hc)⁻¹ v)=(turn p)⁻¹ (chosen p r v) from chosen_backward p hp hf hc v,turn_inv_apply p hp]

theorem complete_connected {n:ℕ}(p:Equiv.Perm (Fin (n+2)×Bool))(hp:Function.Involutive p)(hf:∀x,p x≠x)(hc:Connected p (0,false)):
 ∃e:Encoding n,encoded e=(p:Fin (n+2)×Bool→Fin (n+2)×Bool):=by
 let s:=recovered p hp hf hc
 let b:=labels p (0,false)
 have E:Fin.cons false (fun i:Fin (n+1)=>b i.succ)=b:=by
  funext i
  refine Fin.cases ?_ ?_ i
  · simpa [b] using (root_label p 0).symm
  · intro i;rfl
 refine ⟨(⟨s,recovered_full p hp hf hc⟩,fun i=>b i.succ),?_⟩
 change partner s (Fin.cons false (fun i:Fin (n+1)=>b i.succ))=_
 rw [E];exact recovered_actual p hp hf hc

theorem actual_root_path (s:Equiv.Perm V)(H:Full s)(b:V→Bool)(v:V):Connected (partner s b) (v,b v):=by
 have K:∀ k:ℕ,Relation.ReflTransGen (Step (partner s b)) (v,b v) ((s^k) v,b ((s^k) v)):=by
  intro k;induction k with
  | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (Step (partner s b)) (v,b v) (v,b v))
  | succ k ih =>
    simp only [pow_succ',Equiv.Perm.mul_apply]
    have E:Step (partner s b) ((s^k) v,b ((s^k) v)) (s ((s^k) v),!(b (s ((s^k) v)))):=Or.inl (outgoing s b _).symm
    exact (ih.tail E).tail (Or.inr (by simp))
 rintro ⟨w,i⟩;obtain ⟨k,hk⟩:=H v w
 have J:=K k;rw [hk] at J
 by_cases E:i=b w
 · subst i;exact J
 · exact J.tail (Or.inr (by simp [other_bit i (b w) E]))
#print axioms no_reflected_orbit
#print axioms recovered_full
#print axioms recovered_actual
#print axioms complete_connected
#print axioms actual_root_path
end AdS5CFT4.Protected.QuadraticConnectedGraph
