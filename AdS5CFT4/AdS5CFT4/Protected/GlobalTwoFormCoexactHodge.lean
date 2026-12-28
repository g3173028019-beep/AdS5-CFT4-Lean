import AdS5CFT4.Protected.GlobalTwoFormHodge
/-! Full coexact-angular polarization in the original
Lorentzian AdS5 coframe. All nine increasing two-form slots
and their complement orientation signs are retained. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.Coexact
open Finset Matrix Real
open AdS5CFT4.Protected.GlobalTwoForm
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot Coeff signA)
def ts:Fin 3→Slot:=![{0,2},{0,3},{0,4}]
def rs:Fin 3→Slot:=![{1,2},{1,3},{1,4}]
def ss:Fin 3→Slot:=![{3,4},{2,4},{2,3}]
def trs:Fin 3→Slot:=![{0,1,2},{0,1,3},{0,1,4}]
def tss:Fin 3→Slot:=![{0,3,4},{0,2,4},{0,2,3}]
def rss:Fin 3→Slot:=![{1,3,4},{1,2,4},{1,2,3}]
def sg:Fin 3→ℤ:=![1,-1,1]

def twoAlong(i:Fin 3)(f g h:ℂ):Coeff:=fun J=>
 if J=ts i then f else if J=rs i then g else if J=ss i then (sg i:ℂ)*h else 0
def threeAlong(i:Fin 3)(x y z:ℂ):Coeff:=fun J=>
 if J=trs i then x else if J=tss i then (sg i:ℂ)*y else if J=rss i then (sg i:ℂ)*z else 0

lemma comp_table(i:Fin 3):
 (ts i)ᶜ=rss i ∧ (rs i)ᶜ=tss i ∧ (ss i)ᶜ=trs i ∧
 signA (rss i)= -sg i ∧ signA (tss i)= -sg i ∧ signA (trs i)= -sg i:=by
 fin_cases i <;>decide
lemma signs_sq(i:Fin 3):(sg i:ℂ)^2=1:=by fin_cases i <;>norm_num [sg]
lemma row_distinct(i:Fin 3):
 ts i≠rs i∧ts i≠ss i∧rs i≠ss i∧trs i≠tss i∧trs i≠rss i∧tss i≠rss i:=by
 fin_cases i <;>decide

lemma triple_weights(a b:ℝ)(i:Fin 3):
 (∏k∈rss i,frameScale a b k^2)=a^2*b^4 ∧
 (∏k∈tss i,frameScale a b k^2)=a^2*b^4 ∧
 (∏k∈trs i,frameScale a b k^2)=a^4*b^2:=by
 fin_cases i <;>norm_num [rss,tss,trs,frameScale,prod_insert] <;>ring_nf <;>simp

theorem actual_along_hodge(a b:ℝ)(A:0<a)(B:0<b)(i:Fin 3)(x y z:ℂ)(J:Slot):
 star a b (threeAlong i x y z) J=
 twoAlong i (-z/(b:ℂ)) (-y/(b:ℂ)) (-(b:ℂ)/(a:ℂ)^2*x) J:=by
 obtain ⟨ct,cr,cs,ht,hr,hs⟩:=comp_table i
 obtain ⟨T1,T2,T3,S1,S2,S3⟩:=row_distinct i
 obtain ⟨Pr,Pt,Ps⟩:=triple_weights a b i
 have a0:(a:ℂ)≠0:=by exact_mod_cast A.ne'
 have b0:(b:ℂ)≠0:=by exact_mod_cast B.ne'
 have Q:=signs_sq i
 by_cases H:J=ts i
 · subst J
   simp [star,ct,ht,Pr,twoAlong,threeAlong,S2.symm,S3.symm,vol]
   push_cast;field_simp [a0,b0]
   linear_combination -z*Q
 · by_cases U:J=rs i
   · subst J
     simp [star,cr,hr,Pt,twoAlong,threeAlong,T1.symm,S1.symm,vol]
     push_cast;field_simp [a0,b0]
     linear_combination -y*Q
   · by_cases V:J=ss i
     · subst J
       simp [star,cs,hs,Ps,twoAlong,threeAlong,T2.symm,T3.symm,vol]
       push_cast;field_simp [a0,b0] <;>ring
     · have K:Jᶜ≠rss i:=fun E=>H (compl_injective (E.trans ct.symm))
       have L:Jᶜ≠tss i:=fun E=>U (compl_injective (E.trans cr.symm))
       have M:Jᶜ≠trs i:=fun E=>V (compl_injective (E.trans cs.symm))
       simp [star,twoAlong,threeAlong,H,U,V,K,L,M]

def twoAll(Y:Fin 3→ℂ)(f g h:ℂ):Coeff:=fun J=>∑i,Y i*twoAlong i f g h J
def threeAll(Y:Fin 3→ℂ)(x y z:ℂ):Coeff:=fun J=>∑i,Y i*threeAlong i x y z J

theorem actual_coexact_hodge(a b:ℝ)(A:0<a)(B:0<b)(Y:Fin 3→ℂ)(x y z:ℂ)(J:Slot):
 star a b (threeAll Y x y z) J=
 twoAll Y (-z/(b:ℂ)) (-y/(b:ℂ)) (-(b:ℂ)/(a:ℂ)^2*x) J:=by
 unfold star threeAll twoAll
 simp only [mul_sum]
 apply sum_congr rfl;intro i _
 have H:=actual_along_hodge a b A B i x y z J
 unfold star at H
 rw [←H];ring

#print axioms actual_along_hodge
#print axioms actual_coexact_hodge
end AdS5CFT4.Protected.GlobalTwoForm.Coexact
