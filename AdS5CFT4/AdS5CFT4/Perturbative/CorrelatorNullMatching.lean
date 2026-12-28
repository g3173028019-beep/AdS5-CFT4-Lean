import AdS5CFT4.Perturbative.CorrelatorNullInsertion

/-! Literal two-loop f-graph numerator of arXiv:1108.3557v3
Eq.(2.21) is 1/48 times the S6 orbit sum of three disjoint
unordered pair distances. External labels 0,1,2,3, insertion
labels 4,5. At adjacent null separation only five perfect
matchings survive. The actual Wick-source factor 1/2! from
the two insertions is kept apart from this graph factor. -/
namespace AdS5CFT4.Perturbative.CorrelatorNull
open Finset
abbrev Key:=Finset (Fin 6×Fin 6)
def left(i:Fin 3):Fin 6:=⟨2*i.val,by omega⟩
def right(i:Fin 3):Fin 6:=⟨2*i.val+1,by omega⟩
def orderPair(a b:Fin 6):Fin 6×Fin 6:=(min a b,max a b)
def pairKey(p:Equiv.Perm (Fin 6))(i:Fin 3):Fin 6×Fin 6:=
  orderPair (p (left i)) (p (right i))
def key(p:Equiv.Perm (Fin 6)):Key:=univ.image (pairKey p)
def deadKey:Key:={(0,1),(1,2),(2,3),(0,3)}
def goodKey:Fin 5→Key
  | 0 => {(0,2),(1,3),(4,5)}
  | 1 => {(0,2),(1,4),(3,5)}
  | 2 => {(0,2),(1,5),(3,4)}
  | 3 => {(1,3),(0,4),(2,5)}
  | _ => {(1,3),(0,5),(2,4)}
def dead(p:Equiv.Perm (Fin 6)):Prop:=¬Disjoint (key p) deadKey
instance (p:Equiv.Perm (Fin 6)):Decidable (dead p):=
  inferInstanceAs (Decidable (¬Disjoint (key p) deadKey))

theorem sort_pair(a b:Fin 6):orderPair a b=(a,b)∨orderPair a b=(b,a):=by
  obtain H|H:=le_total a b
  · left;simp [orderPair,min_eq_left H,max_eq_right H]
  · right;simp [orderPair,min_eq_right H,max_eq_left H]

theorem key_injective(p:Equiv.Perm (Fin 6)):Function.Injective (pairKey p):=by
  intro i j H
  unfold pairKey at H
  obtain Ai|Ai:=sort_pair (p (left i)) (p (right i)) <;>
    obtain Aj|Aj:=sort_pair (p (left j)) (p (right j)) <;>
      rw [Ai,Aj] at H
  · have E:=p.injective (congrArg Prod.fst H)
    apply Fin.ext
    have F:=congrArg Fin.val E
    change 2*i.val=2*j.val at F
    omega
  · have E:=p.injective (congrArg Prod.fst H)
    have F:=congrArg Fin.val E
    change 2*i.val=2*j.val+1 at F
    omega
  · have E:=p.injective (congrArg Prod.fst H)
    have F:=congrArg Fin.val E
    change 2*i.val+1=2*j.val at F
    omega
  · have E:=p.injective (congrArg Prod.fst H)
    apply Fin.ext
    have F:=congrArg Fin.val E
    change 2*i.val+1=2*j.val+1 at F
    omega

/-- Fifteen canonical perfect matchings. Rather than reducing a
720-permutation search in the kernel, prove a bijection from this
table times the 3! pair orders and 2³ pair orientations. -/
def rep : Fin 15→Fin 6→Fin 6 :=
  ![![0,1,2,3,4,5],![0,1,2,4,3,5],![0,1,2,5,3,4],
    ![0,2,1,3,4,5],![0,2,1,4,3,5],![0,2,1,5,3,4],
    ![0,3,1,2,4,5],![0,3,1,4,2,5],![0,3,1,5,2,4],
    ![0,4,1,2,3,5],![0,4,1,3,2,5],![0,4,1,5,2,3],
    ![0,5,1,2,3,4],![0,5,1,3,2,4],![0,5,1,4,2,3]]

def repKey(j:Fin 15):Key:=univ.image (fun i:Fin 3=>
    orderPair (rep j (left i)) (rep j (right i)))

theorem rep_bijective:∀j:Fin 15,Function.Bijective (rep j):=by decide
theorem rep_key_inj:Function.Injective repKey:=by decide
def goodIndex : Fin 5→Fin 15:=![3,4,5,10,13]
theorem goodIndex_inj:Function.Injective goodIndex:=by decide
theorem good_rep(j:Fin 5):repKey (goodIndex j)=goodKey j:=
    (show ∀j:Fin 5,repKey (goodIndex j)=goodKey j by decide) j
theorem other_dead(j:Fin 15)(N:j∉univ.image goodIndex):¬Disjoint (repKey j) deadKey:=
    (show ∀j:Fin 15,j∉univ.image goodIndex→¬Disjoint (repKey j) deadKey by decide) j N

noncomputable def repPerm(j:Fin 15):Equiv.Perm (Fin 6):=
    Equiv.ofBijective (rep j) (rep_bijective j)

def slot(i:Fin 3×Bool):Fin 6:=if i.2 then right i.1 else left i.1
theorem slot_bijective:Function.Bijective slot:=by decide
noncomputable def slotEquiv:(Fin 3×Bool)≃Fin 6:=
    Equiv.ofBijective slot slot_bijective

def flip(b f:Bool):Bool:=if f then !b else b
theorem flip_twice(b f:Bool):flip (flip b f) f=b:=by cases b <;>cases f <;>rfl

def block(q:Equiv.Perm (Fin 3))(F:Fin 3→Bool):Equiv.Perm (Fin 3×Bool) where
  toFun i:=(q i.1,flip i.2 (F i.1))
  invFun i:=(q.symm i.1,flip i.2 (F (q.symm i.1)))
  left_inv i:=by simp [flip_twice]
  right_inv i:=by simp [flip_twice]

abbrev Param:=Fin 15×Equiv.Perm (Fin 3)×(Fin 3→Bool)
noncomputable def decode(r:Param):Equiv.Perm (Fin 6):=
    slotEquiv.symm.trans ((block r.2.1 r.2.2).trans
      (slotEquiv.trans (repPerm r.1)))

theorem decode_slot(r:Param)(i:Fin 3)(f:Bool):
    decode r (slot (i,f))=rep r.1 (slot (r.2.1 i,flip f (r.2.2 i))):=by
  change decode r (slotEquiv (i,f))=_
  simp [decode,block,slotEquiv,repPerm]

theorem decode_pair(r:Param)(i:Fin 3):
    pairKey (decode r) i=pairKey (repPerm r.1) (r.2.1 i):=by
  unfold pairKey
  change orderPair (decode r (slot (i,false))) (decode r (slot (i,true)))=_
  rw [decode_slot,decode_slot]
  cases E:r.2.2 i <;>simp [flip,E,slot,repPerm,orderPair,min_comm,max_comm]

theorem decode_key(r:Param):key (decode r)=repKey r.1:=by
  ext e
  simp only [key,repKey,mem_image,mem_univ,true_and,decode_pair]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨r.2.1 i,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨r.2.1.symm i,?_⟩
    rw [Equiv.apply_symm_apply]
    exact hi

theorem decode_inj:Function.Injective decode:=by
  rintro ⟨j,q,F⟩ ⟨k,r,G⟩ E
  have J:j=k:=rep_key_inj (by
    have A:=congrArg key E
    simpa only [decode_key] using A)
  subst k
  have R (i:Fin 3): q i=r i∧F i=G i:=by
    have A:=congrArg (fun p:Equiv.Perm (Fin 6)=>p (slot (i,false))) E
    rw [decode_slot,decode_slot] at A
    change rep j (slot (q i,flip false (F i)))=
      rep j (slot (r i,flip false (G i))) at A
    have B:=slot_bijective.injective ((rep_bijective j).injective A)
    exact ⟨congrArg Prod.fst B,by
      have C:=congrArg Prod.snd B
      cases E₁:F i <;>cases E₂:G i <;>simp_all [flip]⟩
  have Q:q=r:=Equiv.ext (fun i=>(R i).1)
  have D:F=G:=funext (fun i=>(R i).2)
  rw [Q,D]

theorem decode_bijective:Function.Bijective decode:=by
  apply (Fintype.bijective_iff_injective_and_card decode).mpr
  refine ⟨decode_inj,?_⟩
  norm_num [Param,Fintype.card_perm,Fintype.card_fun,Fintype.card_prod]

noncomputable def decodeEquiv:Param≃Equiv.Perm (Fin 6):=
    Equiv.ofBijective decode decode_bijective

theorem genuine_fiber_card(j:Fin 15):
    Fintype.card {p:Equiv.Perm (Fin 6)//key p=repKey j}=48:=by
  let map (z:Equiv.Perm (Fin 3)×(Fin 3→Bool)) :
      {p:Equiv.Perm (Fin 6)//key p=repKey j}:=
    ⟨decode (j,z),decode_key (j,z)⟩
  have A:Function.Injective map:=by
    intro z w E
    have B:=decode_inj (congrArg Subtype.val E)
    exact congrArg Prod.snd B
  have B:Function.Surjective map:=by
    intro p
    obtain ⟨⟨k,z⟩,P⟩:=decode_bijective.surjective p.val
    have K:k=j:=rep_key_inj (by rw [←decode_key (k,z),P,p.property])
    subst k
    exact ⟨z,Subtype.ext P⟩
  rw [←Fintype.card_congr (Equiv.ofBijective map ⟨A,B⟩)]
  norm_num [Fintype.card_perm,Fintype.card_fun,Fintype.card_prod]

noncomputable def numerator(W:Fin 6→Fin 6→ℂ)(p:Equiv.Perm (Fin 6)):ℂ:=
  ∏i:Fin 3,W (p (left i)) (p (right i))

theorem numerator_key(W:Fin 6→Fin 6→ℂ)(sym:∀i j,W i j=W j i)
    (p:Equiv.Perm (Fin 6)):
    numerator W p=∏e∈key p,W e.1 e.2:=by
  unfold numerator key
  rw [prod_image (fun _ _ _ _ H=>key_injective p H)]
  apply prod_congr rfl;intro i _
  obtain H|H:=sort_pair (p (left i)) (p (right i))
  · change W (p (left i)) (p (right i))=W (pairKey p i).1 (pairKey p i).2
    rw [pairKey,H]
  · change W (p (left i)) (p (right i))=W (pairKey p i).1 (pairKey p i).2
    rw [pairKey,H]
    exact sym _ _

theorem dead_numerator(W:Fin 6→Fin 6→ℂ)(sym:∀i j,W i j=W j i)
    (Z:∀e∈deadKey,W e.1 e.2=0)(p:Equiv.Perm (Fin 6))(D:dead p):
    numerator W p=0:=by
  rw [numerator_key W sym]
  obtain ⟨e,E,F⟩:=not_disjoint_iff.mp D
  exact prod_eq_zero E (Z e F)

noncomputable def literalOrbit(W:Fin 6→Fin 6→ℂ):ℂ:=
  (1/48)*∑p:Equiv.Perm (Fin 6),numerator W p

theorem actual_live_orbit(W:Fin 6→Fin 6→ℂ)(sym:∀i j,W i j=W j i)
    (Z:∀e∈deadKey,W e.1 e.2=0):
    literalOrbit W=∑j:Fin 5,∏e∈goodKey j,W e.1 e.2:=by
  classical
  let V (j:Fin 15):ℂ:=∏e∈repKey j,W e.1 e.2
  have E (r:Param):numerator W (decode r)=V r.1:=by
    rw [numerator_key W sym,decode_key]
  unfold literalOrbit
  rw [←Fintype.sum_equiv decodeEquiv (fun r:Param=>numerator W (decode r)) _
      (fun _=>rfl)]
  simp_rw [E]
  rw [Fintype.sum_prod_type]
  have C:Fintype.card (Equiv.Perm (Fin 3)×(Fin 3→Bool))=48:=by
    norm_num [Fintype.card_perm,Fintype.card_fun,Fintype.card_prod]
  simp_rw [sum_const,card_univ,C,nsmul_eq_mul]
  rw [←mul_sum,←mul_assoc]
  norm_num
  have Az (j:Fin 15)(N:j∉univ.image goodIndex):V j=0:=by
    obtain ⟨e,E,F⟩:=not_disjoint_iff.mp (other_dead j N)
    exact prod_eq_zero E (Z e F)
  rw [←sum_subset (s₁:=univ.image goodIndex) (s₂:=univ) (by simp)
    (fun j _ N=>Az j N),sum_image (fun _ _ _ _ H=>goodIndex_inj H)]
  apply sum_congr rfl;intro j _
  simp [V,good_rep]

#print axioms genuine_fiber_card
#print axioms actual_live_orbit
end AdS5CFT4.Perturbative.CorrelatorNull
