import AdS5CFT4.Protected.FourBPSActualWordOdd
/-! Exact dual coefficient propagation for an actual finite-word
supercharge. If a specified bosonic creation label in the target
occurs only on one site, the corresponding odd coproduct has
only that site in its adjoint coefficient readout, including the
true prefix parity phase. No finite enumeration is needed. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open AdS5CFT4.SUSY.Singleton.Stress (signInt)
open Finset

def spinLabel(ch:Bool)(s:Fin 2):BI:=if ch then .inl s else .inr s

lemma added_spin(ch:Bool)(s:Fin 2)(p:Occupation):
 (qAdvance ch s p).1 (spinLabel ch s)=p.1 (spinLabel ch s)+1:=by
 cases ch <;>simp [qAdvance,shiftB,spinLabel,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply]

lemma active_inj(ch:Bool)(s:Fin 2)(p q:Occupation)(hp:qCoefficient ch p≠0)
 (hq:qCoefficient ch q≠0)(h:qAdvance ch s p=qAdvance ch s q):p=q:=by
 have M:p.1=q.1:=add_right_cancel (congrArg Prod.fst h)
 have F:=congrArg Prod.snd h
 refine Prod.ext M ?_
 cases ch
 · have P:2∉p.2:=by intro h;apply hp;simp [qCoefficient,signInt,h]
   have Q:2∉q.2:=by intro h;apply hq;simp [qCoefficient,signInt,h]
   change insert (2:Fin 4) p.2=insert 2 q.2 at F
   simpa only [erase_insert P,erase_insert Q] using congrArg (fun t:Finset (Fin 4)=>t.erase 2) F
 · have P:1∈p.2:=by by_contra h;apply hp;simp [qCoefficient,h]
   have Q:1∈q.2:=by by_contra h;apply hq;simp [qCoefficient,h]
   change p.2.erase 1=q.2.erase 1 at F
   simpa only [insert_erase P,insert_erase Q] using congrArg (fun t:Finset (Fin 4)=>insert 1 t) F

lemma site_coefficient_zero{n:ℕ}(ch:Bool)(j:Fin n)(p:WordOcc n)(h:qCoefficient ch (p j)=0):
 siteCoeff j p ch=0:=by
 unfold siteCoeff
 apply prod_eq_zero (mem_univ j)
 simp [prefixCoeff,h]

def move{n:ℕ}(ch:Bool)(s:Fin 2)(j:Fin n)(p:WordOcc n):WordOcc n:=
 Function.update p j (qAdvance ch s (p j))

lemma move_active_inj{n:ℕ}(ch:Bool)(s:Fin 2)(j:Fin n)(p q:WordOcc n)
 (hp:qCoefficient ch (p j)≠0)(hq:qCoefficient ch (q j)≠0)
 (h:move ch s j p=move ch s j q):p=q:=by
 funext i
 have E:=congrFun h i
 by_cases H:i=j
 · subst i
   apply active_inj ch s (p j) (q j) hp hq
   simpa [move] using E
 · simpa [move,H] using E

lemma other_slot_not_target{n:ℕ}(ch:Bool)(s:Fin 2)(i j:Fin n)(target p:WordOcc n)
 (ne:i≠j)(unique:∀k:Fin n,k≠j→(target k).1 (spinLabel ch s)=0):
 move ch s i p≠target:=by
 intro E
 have H:=congrArg (fun q:WordOcc n=>(q i).1 (spinLabel ch s)) E
 simp only [move,Function.update_self,added_spin,unique i ne] at H
 omega

theorem actual_coordinate_pullback{n:ℕ}(ch:Bool)(s:Fin 2)(j:Fin n)(p:WordOcc n)
 (hp:qCoefficient ch (p j)≠0)
 (unique:∀k:Fin n,k≠j→((move ch s j p) k).1 (spinLabel ch s)=0)(v:WordFock n):
 wordCoord (move ch s j p) (wordOdd n (activeQ ch s) v)=siteCoeff j p ch*wordCoord p v:=by
 have E:(wordCoord (move ch s j p)).comp (wordOdd n (activeQ ch s))=
    siteCoeff j p ch • wordCoord p:=by
   apply (wordBasis n).ext
   intro q
   simp only [LinearMap.comp_apply,LinearMap.smul_apply,original_word_basis,map_sum,map_smul,smul_eq_mul,
     wordCoord_basis]
   change (∑i:Fin n,siteCoeff i q ch*(if move ch s i q=move ch s j p then 1 else 0))=
      siteCoeff j p ch*(if q=p then 1 else 0)
   rw [sum_eq_single j]
   · by_cases Q:q=p
     · subst q;simp
     · rw [if_neg Q,mul_zero]
       by_cases Z:qCoefficient ch (q j)=0
       · rw [site_coefficient_zero ch j q Z,zero_mul]
       · have NE:move ch s j q≠move ch s j p:=fun h=>Q (move_active_inj ch s j q p Z hp h)
         rw [if_neg NE,mul_zero]
   · intro k _ H
     rw [if_neg (other_slot_not_target ch s k j _ q H unique),mul_zero]
   · simp
 exact LinearMap.congr_fun E v

#print axioms active_inj
#print axioms actual_coordinate_pullback
end AdS5CFT4.Protected.FourBPS
