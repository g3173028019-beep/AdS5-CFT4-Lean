import AdS5CFT4.Perturbative.SL21RationalMixing
/-! Actual mixed N=4 chiral field-strength/complex-scalar
sector of the original harmonic action. With only a_1,c_3,c_4
and no b, every physical site has two constituents, hence
exactly F=a², u=ac₃, v=ac₄, Z=c₃c₄ (or zero by CAR).
In the fixed total content a²c₃c₄, FZ mixes with uv.
The raw basis always orders c₃ before c₄; thus its (true,false)
state differs by a minus sign from the site-ordered vu state.
All signs belong to the actual exterior algebra. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open AdS5CFT4.Perturbative.HarmonicCut
open AdS5CFT4.Perturbative.HarmonicCut.SL21 (angularRat angularRat_real physicalBool physicalBool_true sum_smul_const)
set_option backward.isDefEq.respectTransparency false
def packet(p q s t:Bool):List Leg:=[(p,.a 0),(q,.a 0),(s,.c 2),(t,.c 3)]
def mixedWord(s t:Bool):List Leg:=packet (!s) (!t) s t
def mixedState(s t:Bool):Graded:=val (mixedWord s t)
lemma physical_word(s t:Bool):physical (mixedWord s t):=by
 cases s<;>cases t<;>norm_num [physical,mixedWord,packet,siteCharge,charge]
lemma packet_swap(p q s t:Bool):val (packet p q s t)=val (packet q p s t):=by
 simp only [packet,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 exact aa_comm p q _
lemma a_locations(p q s t:Bool)(h:physical (packet p q s t)):
 (p= !s∧q= !t)∨(p= !t∧q= !s):=by
 cases p<;>cases q<;>cases s<;>cases t<;>norm_num [physical,packet,siteCharge,charge] at *
lemma normalize(p q s t:Bool)(h:physical (packet p q s t)):
 val (packet p q s t)=mixedState s t:=by
 obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩:=a_locations _ _ _ _ h
 · rfl
 · rw [packet_swap];rfl
lemma sites4(y:Sites)(h:y.length=4):∃p q s t:Bool,y=[p,q,s,t]:=by
 rcases y with _|⟨p,y⟩
 · simp at h
 rcases y with _|⟨q,y⟩
 · simp at h
 rcases y with _|⟨s,y⟩
 · simp at h
 rcases y with _|⟨t,y⟩
 · simp at h
 cases y
 · exact ⟨p,q,s,t,rfl⟩
 · simp at h
def weightRat(s t:Bool)(y:Sites):ℚ:=
 angularRat (leftMoves (mixedWord s t) y) (rightMoves (mixedWord s t) y) (stay (mixedWord s t) y)
lemma weightRat_eq(s t:Bool)(y:Sites):(weightRat s t y:ℂ)=
 (angularCoeff (leftMoves (mixedWord s t) y) (rightMoves (mixedWord s t) y) (stay (mixedWord s t) y):ℂ):=by
 rw [←angularRat_real];simp [weightRat]
def picked(s t u v:Bool)(y:Sites):ℚ:=
 if physicalBool (reassign (mixedWord s t) y)=true ∧ y[2]?.getD false=u ∧ y[3]?.getD false=v then weightRat s t y else 0
def entry(s t u v:Bool):ℚ:=((choices 4).map (picked s t u v)).sum
def actualTerm(s t:Bool)(y:Sites):Graded:=by
 classical
 exact if physical (reassign (mixedWord s t) y) then (weightRat s t y:ℂ) • val (reassign (mixedWord s t) y) else 0
lemma term_read(s t:Bool)(y:Sites)(h:y.length=4):
 actualTerm s t y=
 (picked s t false false y:ℂ) • mixedState false false+
 (picked s t false true y:ℂ) • mixedState false true+
 (picked s t true false y:ℂ) • mixedState true false+
 (picked s t true true y:ℂ) • mixedState true true:=by
 classical
 obtain ⟨p,q,u,v,rfl⟩:=sites4 y h
 have E:reassign (mixedWord s t) [p,q,u,v]=packet p q u v:=rfl
 unfold actualTerm picked
 rw [E]
 simp only [E,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
 by_cases P:physical (packet p q u v)
 · rw [if_pos P,normalize _ _ _ _ P]
   cases u<;>cases v<;>simp [P,(physicalBool_true _).2 P]
 · simp [P,show physicalBool (packet p q u v)≠true from fun h=>P ((physicalBool_true _).1 h)]
lemma sumRat(l:List Sites)(s t u v:Bool):
 ((l.map (picked s t u v)).sum:ℂ)=(l.map fun y=>(picked s t u v y:ℂ)).sum:=by
 induction l with
 | nil=>simp
 | cons y l ih=>simp [ih]
theorem original_mixed(s t:Bool):
 action (mixedWord s t)=
 (entry s t false false:ℂ) • mixedState false false+
 (entry s t false true:ℂ) • mixedState false true+
 (entry s t true false:ℂ) • mixedState true false+
 (entry s t true true:ℂ) • mixedState true true:=by
 classical
 unfold action
 rw [show (mixedWord s t).length=4 from rfl]
 have J:(choices 4).map (fun y=>if physical (reassign (mixedWord s t) y) then
       algebraMap ℂ Graded (angularCoeff (leftMoves (mixedWord s t) y) (rightMoves (mixedWord s t) y) (stay (mixedWord s t) y):ℂ)*
        val (reassign (mixedWord s t) y) else 0)=(choices 4).map (actualTerm s t):=by
   apply List.map_congr_left;intro y hy
   simp [actualTerm,weightRat_eq,Algebra.smul_def]
 rw [J]
 rw [show (choices 4).map (actualTerm s t)=(choices 4).map (fun y=>
   (picked s t false false y:ℂ) • mixedState false false+
   (picked s t false true y:ℂ) • mixedState false true+
   (picked s t true false y:ℂ) • mixedState true false+
   (picked s t true true y:ℂ) • mixedState true true) by
     apply List.map_congr_left;intro y hy;exact term_read s t y (size_choice _ _ hy)]
 simp only [List.sum_map_add,sum_smul_const,←sumRat,entry]
def table(s t u v:Bool):ℚ:=
 if s=t then if u=v then if u=s then 3/2 else -1/2 else 1
 else if u=v then 1/2 else if s=u then 2 else 0
theorem measured_mixed(s t u v:Bool):entry s t u v=table s t u v:=by
 cases s<;>cases t<;>cases u<;>cases v<;>decide +kernel
theorem actual_mixed_read(s t:Bool):
 action (mixedWord s t)=
 (table s t false false:ℂ) • mixedState false false+
 (table s t false true:ℂ) • mixedState false true+
 (table s t true false:ℂ) • mixedState true false+
 (table s t true true:ℂ) • mixedState true true:=by rw [original_mixed];simp_rw [measured_mixed]
#print axioms original_mixed
#print axioms actual_mixed_read
end AdS5CFT4.SUSY.GaugeScalarMixed
