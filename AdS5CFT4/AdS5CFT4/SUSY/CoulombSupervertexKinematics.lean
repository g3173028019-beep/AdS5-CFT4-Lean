import AdS5CFT4.SUSY.MHVComponent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-! Actual complex on-shell four-particle momentum conservation
and its complementary two-minor identity. All four particles
are outgoing. The chart <01>≠0 is the usual regular Klein/Plücker
chart; no generic bracket replacement is postulated. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.Coulomb
open AdS5CFT4.SUSY
abbrev Spinors:=Fin 4→Weyl
lemma momentum_v0(u v:Spinors)(h:∀α d,totalP u v α d=0)(d:Fin 2):
 bracket u 0 1*v 0 d=bracket u 1 2*v 2 d+bracket u 1 3*v 3 d:=by
 have h0:=h 0 d
 have h1:=h 1 d
 simp only [totalP,momentum,Fin.sum_univ_four] at h0 h1
 unfold bracket
 linear_combination u 1 1*h0-u 1 0*h1
lemma momentum_v1(u v:Spinors)(h:∀α d,totalP u v α d=0)(d:Fin 2):
 bracket u 0 1*v 1 d= -(bracket u 0 2*v 2 d+bracket u 0 3*v 3 d):=by
 have h0:=h 0 d
 have h1:=h 1 d
 simp only [totalP,momentum,Fin.sum_univ_four] at h0 h1
 unfold bracket
 linear_combination u 0 0*h1-u 0 1*h0
lemma plucker_four(u:Spinors):
 bracket u 0 2*bracket u 1 3-bracket u 0 3*bracket u 1 2=
 bracket u 0 1*bracket u 2 3:=by unfold bracket;ring
lemma comp02(u v:Spinors)(h:∀α d,totalP u v α d=0):
 bracket u 0 1*bracket v 0 2= -(bracket u 1 3*bracket v 2 3):=by
 change _*(v 0 0*v 2 1-v 0 1*v 2 0)=_
 calc
  _=(bracket u 0 1*v 0 0)*v 2 1-(bracket u 0 1*v 0 1)*v 2 0:=by ring
  _=_:=by rw [momentum_v0 u v h 0,momentum_v0 u v h 1];unfold bracket;ring
lemma comp03(u v:Spinors)(h:∀α d,totalP u v α d=0):
 bracket u 0 1*bracket v 0 3= bracket u 1 2*bracket v 2 3:=by
 change _*(v 0 0*v 3 1-v 0 1*v 3 0)=_
 calc
  _=(bracket u 0 1*v 0 0)*v 3 1-(bracket u 0 1*v 0 1)*v 3 0:=by ring
  _=_:=by rw [momentum_v0 u v h 0,momentum_v0 u v h 1];unfold bracket;ring
lemma comp12(u v:Spinors)(h:∀α d,totalP u v α d=0):
 bracket u 0 1*bracket v 1 2=bracket u 0 3*bracket v 2 3:=by
 change _*(v 1 0*v 2 1-v 1 1*v 2 0)=_
 calc
  _=(bracket u 0 1*v 1 0)*v 2 1-(bracket u 0 1*v 1 1)*v 2 0:=by ring
  _=_:=by rw [momentum_v1 u v h 0,momentum_v1 u v h 1];unfold bracket;ring
lemma comp13(u v:Spinors)(h:∀α d,totalP u v α d=0):
 bracket u 0 1*bracket v 1 3= -(bracket u 0 2*bracket v 2 3):=by
 change _*(v 1 0*v 3 1-v 1 1*v 3 0)=_
 calc
  _=(bracket u 0 1*v 1 0)*v 3 1-(bracket u 0 1*v 1 1)*v 3 0:=by ring
  _=_:=by rw [momentum_v1 u v h 0,momentum_v1 u v h 1];unfold bracket;ring
lemma comp01(u v:Spinors)(h:∀α d,totalP u v α d=0)(ha:bracket u 0 1≠0):
 bracket u 0 1*bracket v 0 1=bracket u 2 3*bracket v 2 3:=by
 apply mul_left_cancel₀ ha
 calc
  _=(bracket u 0 1*v 0 0)*(bracket u 0 1*v 1 1)-
    (bracket u 0 1*v 0 1)*(bracket u 0 1*v 1 0):=by unfold bracket;ring
  _=(bracket u 0 2*bracket u 1 3-bracket u 0 3*bracket u 1 2)*bracket v 2 3:=by
   rw [momentum_v0 u v h 0,momentum_v0 u v h 1,momentum_v1 u v h 0,momentum_v1 u v h 1]
   unfold bracket;ring
  _=_:=by rw [plucker_four];ring

def pair6:Fin 6→Fin 4×Fin 4:=![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def pairSign:Fin 6→ℂ:=![1,-1,1,1,-1,1]
def angle(u:Spinors)(p:Fin 6):ℂ:=bracket u (pair6 p).1 (pair6 p).2
def dualSquare(v:Spinors)(p:Fin 6):ℂ:=pairSign p*angle v p.rev
theorem actual_complementary_minor(u v:Spinors)(h:∀α d,totalP u v α d=0)
 (ha:bracket u 0 1≠0)(p:Fin 6):
 bracket u 0 1*dualSquare v p=bracket v 2 3*angle u p:=by
 fin_cases p <;>simp [dualSquare,angle,pair6,pairSign,Fin.rev]
 · ring
 · linear_combination -comp13 u v h
 · linear_combination comp12 u v h
 · linear_combination comp03 u v h
 · linear_combination -comp02 u v h
 · linear_combination comp01 u v h ha
#print axioms momentum_v0
#print axioms comp01
#print axioms actual_complementary_minor
end AdS5CFT4.SUSY.Ward.Coulomb
