import AdS5CFT4.Perturbative.HarmonicFullAction
/-! Actual positive-helicity F_{11} is two a_1 oscillators;
its divided D_{1 dot1} jets add matched a and b pairs.
No fermionic oscillator occurs in the two-site source, so every
physical reallocation preserves this actual maximally chiral
field-strength family. The canonical form follows from counts
of the commuting creation operators and the two central charges,
not an assumed closed scalar light-ray sector. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.GluonCollinear
open AdS5CFT4.Perturbative.HarmonicCut
set_option backward.isDefEq.respectTransparency false
def aVar(s:Bool):Bos:=MvPolynomial.X (s,false,0)
def bVar(s:Bool):Bos:=MvPolynomial.X (s,true,0)
def pure(w:List Leg):Prop:=∀x∈w,x.2=Species.a 0∨x.2=Species.b 0
def countA(s:Bool)(w:List Leg):ℕ:=(w.filter fun x=>x.1==s && decide (x.2=Species.a 0)).length
def countB(s:Bool)(w:List Leg):ℕ:=(w.filter fun x=>x.1==s && decide (x.2=Species.b 0)).length
def totalB(w:List Leg):ℕ:=(w.filter fun x=>decide (x.2=Species.b 0)).length
def counted(w:List Leg):Bos:=
 aVar false^countA false w*bVar false^countB false w*
 aVar true^countA true w*bVar true^countB true w
lemma pure_tail(x:Leg)(w:List Leg)(H:pure (x::w)):pure w:=by
 intro y hy;exact H y (List.mem_cons_of_mem x hy)
lemma counted_a(s:Bool)(w:List Leg):counted ((s,Species.a 0)::w)=aVar s*counted w:=by
 cases s<;>simp [counted,countA,countB,aVar,bVar,pow_succ]<;>ring
lemma counted_b(s:Bool)(w:List Leg):counted ((s,Species.b 0)::w)=bVar s*counted w:=by
 cases s<;>simp [counted,countA,countB,aVar,bVar,pow_succ]<;>ring
lemma counted_val(w:List Leg)(H:pure w):val w=algebraMap Bos Graded (counted w):=by
 induction w with
 | nil=>simp [counted,val,countA,countB]
 | cons x w ih=>
   have P:=H x List.mem_cons_self
   rw [show val (x::w)=create x*val w by rfl,ih (pure_tail _ _ H)]
   rcases x with ⟨p,x⟩
   rcases P with rfl|rfl
   · rw [counted_a,map_mul];rfl
   · rw [counted_b,map_mul];rfl
lemma charge_count(s:Bool)(w:List Leg)(H:pure w):
 siteCharge s w=(countA s w:ℤ)-(countB s w:ℤ):=by
 induction w with
 | nil=>simp [siteCharge,countA,countB]
 | cons x w ih=>
   have P:=H x List.mem_cons_self
   have T:=ih (pure_tail _ _ H)
   rcases x with ⟨p,x⟩
   rcases P with rfl|rfl <;>cases p <;>cases s <;>
    simp [siteCharge,countA,countB,charge,List.filter_cons] at T ⊢ <;>omega
lemma countB_split(w:List Leg):countB false w+countB true w=totalB w:=by
 induction w with
 | nil=>rfl
 | cons x w ih=>
   rcases x with ⟨p,x⟩
   cases p<;>by_cases Q:x=Species.b 0<;>simp [countB,totalB,Q] at ih ⊢<;>omega
lemma pure_reassign(w:List Leg)(y:Sites)(H:pure w):pure (reassign w y):=by
 induction w generalizing y with
 | nil=>simp [pure,reassign]
 | cons x w ih=>
   cases y with
   | nil=>simp [pure,reassign]
   | cons q y=>
     intro z hz
     change z ∈ (q,x.2)::reassign w y at hz
     rcases List.mem_cons.mp hz with rfl|T
     · exact H x List.mem_cons_self
     · exact ih y (pure_tail _ _ H) _ T
lemma reassign_totalB(w:List Leg)(y:Sites)(H:w.length=y.length):
 totalB (reassign w y)=totalB w:=by
 induction w generalizing y with
 | nil=>simp [totalB,reassign]
 | cons x w ih=>
   cases y with
   | nil=>simp at H
   | cons q y=>
     have E:=ih y (by simpa using H)
     change totalB ((q,x.2)::reassign w y)=totalB (x::w)
     by_cases B:x.2=Species.b 0 <;>simp [totalB,List.filter_cons,B] at E ⊢<;>omega
def gWord(k l:ℕ):List Leg:=
 List.replicate (k+2) (false,Species.a 0)++List.replicate k (false,Species.b 0)++
 List.replicate (l+2) (true,Species.a 0)++List.replicate l (true,Species.b 0)
lemma gWord_pure(k l:ℕ):pure (gWord k l):=by
 intro x h
 simp [gWord,List.mem_append,List.mem_replicate] at h
 rcases h with h|h|h|h <;>rcases h with ⟨_,rfl⟩ <;>simp
lemma gWord_totalB(k l:ℕ):totalB (gWord k l)=k+l:=by
 simp [totalB,gWord,List.filter_append,List.filter_replicate]
def rawState(n k:ℕ):Graded:=algebraMap Bos Graded
 (aVar false^(k+2)*bVar false^k*aVar true^(n-k+2)*bVar true^(n-k))
theorem phys_state(k l:ℕ)(y:Sites)(H:(gWord k l).length=y.length)(P:physical (reassign (gWord k l) y)):
 val (reassign (gWord k l) y)=rawState (k+l) (countB false (reassign (gWord k l) y)):=by
 let w:=reassign (gWord k l) y
 have G:pure w:=pure_reassign _ _ (gWord_pure k l)
 have L:countA false w=countB false w+2:=by
   have E:=charge_count false w G;have F:=P.1;change siteCharge false w=2 at F;omega
 have R:countA true w=countB true w+2:=by
   have E:=charge_count true w G;have F:=P.2;change siteCharge true w=2 at F;omega
 have T:countB false w+countB true w=k+l:=by rw [countB_split,reassign_totalB _ _ H,gWord_totalB]
 have E:k+l-countB false w=countB true w:=by omega
 change val w=rawState (k+l) (countB false w)
 rw [counted_val w G,counted,rawState,L,R,E]
#print axioms counted_val
#print axioms phys_state
end AdS5CFT4.SUSY.GluonCollinear
