import AdS5CFT4.Protected.FlavorWickWords
import AdS5CFT4.Protected.ColorLoops

/-! The literal nonextremal degree-(3,3,4) three-boundary color
network. One AB, two AC and two BC propagators use independent
complex matrix flavors. There are two cyclically distinct C
words (YYZZ and YZYZ). The conjugate matrix factors are read with
the actual transposition of ordered color indices. -/
noncomputable section
namespace AdS5CFT4.Protected.Nonextremal334
open Finset
open AdS5CFT4.Protected.ColorLoops (consistent cycles coloring_count)
open scoped Classical

def cyclic:Equiv.Perm (Fin 10) where
 toFun:=![1,2,0,4,5,3,7,8,9,6]
 invFun:=![2,0,1,5,3,4,9,6,7,8]
 left_inv:=by intro i;fin_cases i <;>decide
 right_inv:=by intro i;fin_cases i <;>decide

def hsite:Fin 5→Fin 10:=![0,1,2,4,5]
def asite(alt:Bool):Fin 5→Fin 10:=
 if alt then ![3,6,8,7,9] else ![3,6,7,8,9]

def site(alt:Bool):(Fin 5⊕Fin 5)≃Fin 10 where
 toFun:=Sum.elim hsite (asite alt)
 invFun:=if alt then ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inr 0,Sum.inl 3,Sum.inl 4,
     Sum.inr 1,Sum.inr 3,Sum.inr 2,Sum.inr 4]
   else ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inr 0,Sum.inl 3,Sum.inl 4,
     Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4]
 left_inv:=by intro s;cases alt <;>cases s <;>rename_i i <;>fin_cases i <;>decide
 right_inv:=by intro i;cases alt <;>fin_cases i <;>decide

def flavor:Fin 5→Fin 3:=![0,1,1,2,2]
def swapY:Equiv.Perm (Fin 5):=Equiv.swap 1 2
def swapZ:Equiv.Perm (Fin 5):=Equiv.swap 3 4
def pairPerm(b c:Bool):Equiv.Perm (Fin 5):=(if b then swapY else 1)*(if c then swapZ else 1)

lemma pair_preserves(b c:Bool):flavor∘pairPerm b c=flavor:=by
 funext i;cases b <;>cases c <;>fin_cases i <;>decide

lemma preserve_zero(p:Equiv.Perm (Fin 5))(h:flavor∘p=flavor):p 0=0:=by
 have E:=congrFun h 0
 change flavor (p 0)=flavor 0 at E
 have F:∀i:Fin 5,flavor i=flavor 0→i=0:=by intro i;fin_cases i <;>decide
 exact F _ E
lemma preserve_Y(p:Equiv.Perm (Fin 5))(h:flavor∘p=flavor):
 (p 1=1 ∨ p 1=2)∧(p 2=1 ∨ p 2=2):=by
 have F:∀i:Fin 5,flavor i=flavor 1→i=1∨i=2:=by intro i;fin_cases i <;>decide
 exact ⟨F _ (congrFun h 1),F _ (congrFun h 2)⟩
lemma preserve_Z(p:Equiv.Perm (Fin 5))(h:flavor∘p=flavor):
 (p 3=3 ∨ p 3=4)∧(p 4=3 ∨ p 4=4):=by
 have F:∀i:Fin 5,flavor i=flavor 3→i=3∨i=4:=by intro i;fin_cases i <;>decide
 exact ⟨F _ (congrFun h 3),F _ (congrFun h 4)⟩

lemma preserve_classifies(p:Equiv.Perm (Fin 5))(h:flavor∘p=flavor):
 ∃b c:Bool,p=pairPerm b c:=by
 have H0:=preserve_zero p h
 have ⟨H1,H2⟩:=preserve_Y p h
 have ⟨H3,H4⟩:=preserve_Z p h
 have E12:p 1≠p 2:=p.injective.ne (by decide)
 have E34:p 3≠p 4:=p.injective.ne (by decide)
 rcases H1 with h1|h1
 · have h2:p 2=2:=H2.resolve_left (fun E=>E12 (h1.trans E.symm))
   rcases H3 with h3|h3
   · have h4:p 4=4:=H4.resolve_left (fun E=>E34 (h3.trans E.symm))
     refine ⟨false,false,?_⟩
     apply Equiv.ext;intro i;fin_cases i
     · change p 0=pairPerm false false 0;rw [H0];decide
     · change p 1=pairPerm false false 1;rw [h1];decide
     · change p 2=pairPerm false false 2;rw [h2];decide
     · change p 3=pairPerm false false 3;rw [h3];decide
     · change p 4=pairPerm false false 4;rw [h4];decide
   · have h4:p 4=3:=H4.resolve_right (fun E=>E34 (h3.trans E.symm))
     refine ⟨false,true,?_⟩
     apply Equiv.ext;intro i;fin_cases i
     · change p 0=pairPerm false true 0;rw [H0];decide
     · change p 1=pairPerm false true 1;rw [h1];decide
     · change p 2=pairPerm false true 2;rw [h2];decide
     · change p 3=pairPerm false true 3;rw [h3];decide
     · change p 4=pairPerm false true 4;rw [h4];decide
 · have h2:p 2=1:=H2.resolve_right (fun E=>E12 (h1.trans E.symm))
   rcases H3 with h3|h3
   · have h4:p 4=4:=H4.resolve_left (fun E=>E34 (h3.trans E.symm))
     refine ⟨true,false,?_⟩
     apply Equiv.ext;intro i;fin_cases i
     · change p 0=pairPerm true false 0;rw [H0];decide
     · change p 1=pairPerm true false 1;rw [h1];decide
     · change p 2=pairPerm true false 2;rw [h2];decide
     · change p 3=pairPerm true false 3;rw [h3];decide
     · change p 4=pairPerm true false 4;rw [h4];decide
   · have h4:p 4=3:=H4.resolve_right (fun E=>E34 (h3.trans E.symm))
     refine ⟨true,true,?_⟩
     apply Equiv.ext;intro i;fin_cases i
     · change p 0=pairPerm true true 0;rw [H0];decide
     · change p 1=pairPerm true true 1;rw [h1];decide
     · change p 2=pairPerm true true 2;rw [h2];decide
     · change p 3=pairPerm true true 3;rw [h3];decide
     · change p 4=pairPerm true true 4;rw [h4];decide

lemma pair_at_y(b c:Bool):pairPerm b c 1=if b then 2 else 1:=by cases b <;>cases c <;>decide
lemma pair_at_z(b c:Bool):pairPerm b c 3=if c then 4 else 3:=by cases b <;>cases c <;>decide
lemma pair_injective:Function.Injective (fun bc:Bool×Bool=>pairPerm bc.1 bc.2):=by
 rintro ⟨b,c⟩ ⟨d,e⟩ H
 have L:=congrArg (fun p:Equiv.Perm (Fin 5)=>p 1) H
 have R:=congrArg (fun p:Equiv.Perm (Fin 5)=>p 3) H
 change pairPerm b c 1=pairPerm d e 1 at L
 change pairPerm b c 3=pairPerm d e 3 at R
 rw [pair_at_y,pair_at_y] at L
 rw [pair_at_z,pair_at_z] at R
 cases b <;>cases c <;>cases d <;>cases e <;>simp_all

def validEquiv:(Bool×Bool)≃{p:Equiv.Perm (Fin 5)//flavor∘p=flavor}:=
 Equiv.ofBijective (fun bc=>⟨pairPerm bc.1 bc.2,pair_preserves bc.1 bc.2⟩)
 ⟨fun a b h=>pair_injective (congrArg Subtype.val h),by
   intro p;obtain ⟨b,c,h⟩:=preserve_classifies p.val p.property
   exact ⟨(b,c),Subtype.ext h.symm⟩⟩

def pairOnSum(p:Equiv.Perm (Fin 5)):Equiv.Perm (Fin 5⊕Fin 5) where
 toFun:=Sum.elim (fun i=>Sum.inr (p.symm i)) (fun i=>Sum.inl (p i))
 invFun:=Sum.elim (fun i=>Sum.inr (p.symm i)) (fun i=>Sum.inl (p i))
 left_inv:=by intro i;cases i <;>simp
 right_inv:=by intro i;cases i <;>simp

def alpha(alt:Bool)(p:Equiv.Perm (Fin 5)):Equiv.Perm (Fin 10):=
 (site alt).symm.trans ((pairOnSum p).trans (site alt))
def loop(alt:Bool)(p:Equiv.Perm (Fin 5)):Equiv.Perm (Fin 10):=cyclic*alpha alt p

lemma alpha_left(alt:Bool)(p:Equiv.Perm (Fin 5))(i:Fin 5):
 alpha alt p (hsite i)=asite alt (p.symm i):=by
 change alpha alt p (site alt (Sum.inl i))=site alt (Sum.inr (p.symm i))
 simp [alpha,pairOnSum]
lemma alpha_right(alt:Bool)(p:Equiv.Perm (Fin 5))(i:Fin 5):
 alpha alt p (asite alt i)=hsite (p i):=by
 change alpha alt p (site alt (Sum.inr i))=site alt (Sum.inl (p i))
 simp [alpha,pairOnSum]

abbrev Label(N:ℕ):=Fin 3×Fin N×Fin N
abbrev Color(N:ℕ):=Fin 10→Fin N
def holo{N:ℕ}(u:Color N)(i:Fin 5):Label N:=(flavor i,u (hsite i),u (cyclic (hsite i)))
def anti{N:ℕ}(alt:Bool)(u:Color N)(i:Fin 5):Label N:=(flavor i,u (cyclic (asite alt i)),u (asite alt i))

lemma sewing_flavor{N:ℕ}(alt:Bool)(u:Color N)(p:Equiv.Perm (Fin 5))
 (H:holo u∘p=anti alt u):flavor∘p=flavor:=by
 funext i;exact congrArg Prod.fst (congrFun H i)

theorem actual_match_iff{N:ℕ}(alt:Bool)(u:Color N)(p:Equiv.Perm (Fin 5))
 (hp:flavor∘p=flavor):holo u∘p=anti alt u↔consistent (loop alt p) u:=by
 constructor
 · intro h k
   obtain ⟨j,rfl⟩:=(site alt).surjective k
   cases j with
   | inl i=>
    have H:=congrArg (fun a:Label N=>a.2.1) (congrFun h (p.symm i))
    change u (hsite (p (p.symm i)))=u (cyclic (asite alt (p.symm i))) at H
    rw [p.apply_symm_apply] at H
    change u (cyclic (alpha alt p (hsite i)))=u (hsite i)
    rw [alpha_left];exact H.symm
   | inr i=>
    have H:=congrArg (fun a:Label N=>a.2.2) (congrFun h i)
    change u (cyclic (hsite (p i)))=u (asite alt i) at H
    change u (cyclic (alpha alt p (asite alt i)))=u (asite alt i)
    rw [alpha_right];exact H
 · intro h
   funext i
   apply Prod.ext
   · exact congrFun hp i
   · apply Prod.ext
     · have A:=h (hsite (p i))
       change u (cyclic (alpha alt p (hsite (p i))))=u (hsite (p i)) at A
       rw [alpha_left,p.symm_apply_apply] at A
       exact A.symm
     · have A:=h (asite alt i)
       change u (cyclic (alpha alt p (asite alt i)))=u (asite alt i) at A
       rw [alpha_right] at A
       exact A

#print axioms preserve_classifies
#print axioms actual_match_iff
end AdS5CFT4.Protected.Nonextremal334
