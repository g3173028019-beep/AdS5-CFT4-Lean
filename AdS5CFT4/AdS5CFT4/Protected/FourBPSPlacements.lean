import AdS5CFT4.Protected.FourBPSSelectedDescendant
/-! All allowed placements of the original four independent
spin components on four physical singleton sites. Two same
chirality components cannot occupy the same site (the same
R-label is removed/inserted twice); opposite chirality may
share a site. These are 4·3·4·3 distinct true Fock occupations. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open AdS5CFT4.SUSY.Singleton.Stress (signInt)
open Finset

abbrev DifferentPair:={p:Fin 4×Fin 4 // p.1≠p.2}
abbrev Placement:=DifferentPair×DifferentPair
def L0(c:Placement):Fin 4:=c.1.val.1
def L1(c:Placement):Fin 4:=c.1.val.2
def R0(c:Placement):Fin 4:=c.2.val.1
def R1(c:Placement):Fin 4:=c.2.val.2
lemma left_ne(c:Placement):L0 c≠L1 c:=c.1.property
lemma right_ne(c:Placement):R0 c≠R1 c:=c.2.property

def w1(c:Placement):WordOcc 4:=move true 0 (L0 c) p0
def w2(c:Placement):WordOcc 4:=move true 1 (L1 c) (w1 c)
def w3(c:Placement):WordOcc 4:=move false 0 (R0 c) (w2 c)
def w4(c:Placement):WordOcc 4:=move false 1 (R1 c) (w3 c)

-- The full boson counts of each independent spin label.
lemma move_boson{n:ℕ}(ch:Bool)(s:Fin 2)(j k:Fin n)(p:WordOcc n):
 ((move ch s j p) k).1=(p k).1+(if k=j then shiftB ch s else 0):=by
 by_cases h:k=j
 · subst k;simp [move,qAdvance]
 · simp [move,h]

lemma move_spin{n:ℕ}(ch:Bool)(s:Fin 2)(j k:Fin n)(p:WordOcc n)(b:BI):
 ((move ch s j p) k).1 b=(p k).1 b+(if k=j∧b=spinLabel ch s then 1 else 0):=by
 rw [move_boson,Finsupp.add_apply]
 cases ch <;> by_cases h:k=j <;>
 simp [h,shiftB,spinLabel,aStep,bStep,Finsupp.single_apply]

lemma w1_spin(c:Placement)(k:Fin 4)(b:BI):((w1 c) k).1 b=if k=L0 c∧b=.inl 0 then 1 else 0:=by
 rw [w1,move_spin];simp [p0,zOcc,spinLabel]
lemma w2_spin(c:Placement)(k:Fin 4)(b:BI):((w2 c) k).1 b=
  (if k=L0 c∧b=.inl 0 then 1 else 0)+(if k=L1 c∧b=.inl 1 then 1 else 0):=by
 rw [w2,move_spin,w1_spin];rfl
lemma w3_spin(c:Placement)(k:Fin 4)(b:BI):((w3 c) k).1 b=
  (if k=L0 c∧b=.inl 0 then 1 else 0)+(if k=L1 c∧b=.inl 1 then 1 else 0)+
  (if k=R0 c∧b=.inr 0 then 1 else 0):=by
 rw [w3,move_spin,w2_spin];rfl
lemma w4_spin(c:Placement)(k:Fin 4)(b:BI):((w4 c) k).1 b=
  (if k=L0 c∧b=.inl 0 then 1 else 0)+(if k=L1 c∧b=.inl 1 then 1 else 0)+
  (if k=R0 c∧b=.inr 0 then 1 else 0)+(if k=R1 c∧b=.inr 1 then 1 else 0):=by
 rw [w4,move_spin,w3_spin];rfl

lemma target_placement_inj:Function.Injective w4:=by
 intro c d h
 have E(k:Fin 4)(b:BI):((w4 c) k).1 b=((w4 d) k).1 b:=congrArg (fun p:WordOcc 4=>(p k).1 b) h
 have l:L0 c=L0 d:=by simpa [w4_spin] using E (L0 c) (.inl 0)
 have m:L1 c=L1 d:=by simpa [w4_spin] using E (L1 c) (.inl 1)
 have r:R0 c=R0 d:=by simpa [w4_spin] using E (R0 c) (.inr 0)
 have t:R1 c=R1 d:=by simpa [w4_spin] using E (R1 c) (.inr 1)
 exact Prod.ext (Subtype.ext (Prod.ext l m)) (Subtype.ext (Prod.ext r t))

lemma w1_unique(c:Placement)(k:Fin 4)(ne:k≠L0 c):
 ((w1 c) k).1 (spinLabel true 0)=0:=by simp [w1_spin,spinLabel,ne]
lemma w2_unique(c:Placement)(k:Fin 4)(ne:k≠L1 c):
 ((w2 c) k).1 (spinLabel true 1)=0:=by simp [w2_spin,spinLabel,ne]
lemma w3_unique(c:Placement)(k:Fin 4)(ne:k≠R0 c):
 ((w3 c) k).1 (spinLabel false 0)=0:=by simp [w3_spin,spinLabel,ne]
lemma w4_unique(c:Placement)(k:Fin 4)(ne:k≠R1 c):
 ((w4 c) k).1 (spinLabel false 1)=0:=by simp [w4_spin,spinLabel,ne]

lemma w2_labels(c:Placement)(k:Fin 4):((w2 c) k).2=if k=L0 c∨k=L1 c then {0} else {0,1}:=by
 unfold w2 w1 move
 by_cases H:k=L1 c
 · subst k
   rw [Function.update_self,Function.update_of_ne (Ne.symm (left_ne c))]
   simp [p0,left_read]
 · rw [Function.update_of_ne H]
   by_cases K:k=L0 c
   · subst k;rw [Function.update_self];simp [p0,left_read]
   · simp [Function.update_of_ne K,H,K,p0,zOcc]

lemma w3_no_two(c:Placement)(k:Fin 4)(h:k≠R0 c):2∉((w3 c) k).2:=by
 unfold w3 move
 rw [Function.update_of_ne h,w2_labels]
 split_ifs <;>decide

lemma q1_legal(c:Placement):qCoefficient true (p0 (L0 c))≠0:=by simp [p0,phase_left]
lemma q2_legal(c:Placement):qCoefficient true (w1 c (L1 c))≠0:=by
 unfold w1 move
 rw [Function.update_of_ne (Ne.symm (left_ne c))]
 simp [p0,phase_left]
lemma q3_legal(c:Placement):qCoefficient false (w2 c (R0 c))≠0:=by
 simp [qCoefficient,w2_labels]
 split_ifs <;>decide
lemma q4_legal(c:Placement):qCoefficient false (w3 c (R1 c))≠0:=by
 have E:=w3_no_two c (R1 c) (Ne.symm (right_ne c))
 simp [qCoefficient,signInt,E]

theorem placement_count:Fintype.card Placement=144:=by
 have H:Fintype.card DifferentPair=12:=by decide
 rw [Fintype.card_prod,H]

#print axioms target_placement_inj
#print axioms q4_legal
#print axioms placement_count
end AdS5CFT4.Protected.FourBPS
