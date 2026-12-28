import AdS5CFT4.Protected.FourBPSBackwardWord
/-! The actual p=4 highest scalar seed Z^⊗4. Four selected
supercharges Q_0,1 Q_1,1 and barQ_0,2 barQ_1,2 yield a genuine
nonzero component with one Weyl spinor on each of four sites.
The exact measured coefficient is read by iterating the proven
dual coproduct, not by an unverified finite packet evaluation. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open AdS5CFT4.SUSY.Singleton.Stress (signInt)
open Finset

def zOcc:Occupation:=(0,{0,1})
def p0:WordOcc 4:=fun _=>zOcc
def p1:WordOcc 4:=move true 0 0 p0
def p2:WordOcc 4:=move true 1 1 p1
def p3:WordOcc 4:=move false 0 2 p2
def p4:WordOcc 4:=move false 1 3 p3
def fourPrimary:WordFock 4:=wordBasis 4 p0
def d1:WordFock 4:=wordOdd 4 (activeQ true 0) fourPrimary
def d2:WordFock 4:=wordOdd 4 (activeQ true 1) d1
def d3:WordFock 4:=wordOdd 4 (activeQ false 0) d2
def d4:WordFock 4:=wordOdd 4 (activeQ false 1) d3

lemma p1_read:p1=![qAdvance true 0 zOcc,zOcc,zOcc,zOcc]:=by
 funext i;fin_cases i <;>rfl
lemma p2_read:p2=![qAdvance true 0 zOcc,qAdvance true 1 zOcc,zOcc,zOcc]:=by
 funext i;fin_cases i <;>rfl
lemma p3_read:p3=![qAdvance true 0 zOcc,qAdvance true 1 zOcc,qAdvance false 0 zOcc,zOcc]:=by
 funext i;fin_cases i <;>rfl
lemma p4_read:p4=![qAdvance true 0 zOcc,qAdvance true 1 zOcc,qAdvance false 0 zOcc,qAdvance false 1 zOcc]:=by
 funext i;fin_cases i <;>rfl
lemma left_read(i:Fin 2):qAdvance true i zOcc=(aStep i,{0}) :=by
 unfold qAdvance shiftB zOcc
 norm_num [show ({0,1}:Finset (Fin 4)).erase 1={0} by decide]
lemma right_read(i:Fin 2):qAdvance false i zOcc=(bStep i,{0,1,2}) :=by
 unfold qAdvance shiftB zOcc
 norm_num [show insert (2:Fin 4) ({0,1}:Finset (Fin 4))={0,1,2} by decide]

lemma phase_left:qCoefficient true zOcc= -1:=by
 decide
lemma phase_right:qCoefficient false zOcc=1:=by
 norm_num [qCoefficient,zOcc,signInt,show ({0,1}:Finset (Fin 4)).filter (·<2)={0,1} by decide]

lemma unique1(k:Fin 4)(ne:k≠0):(p1 k).1 (spinLabel true 0)=0:=by
 rw [p1_read]
 fin_cases k <;>simp [qAdvance,shiftB,zOcc,spinLabel,left_read,aStep,Finsupp.single_apply] at ne ⊢
lemma unique2(k:Fin 4)(ne:k≠1):(p2 k).1 (spinLabel true 1)=0:=by
 rw [p2_read]
 fin_cases k <;>simp [qAdvance,shiftB,zOcc,spinLabel,left_read,aStep,Finsupp.single_apply] at ne ⊢
lemma unique3(k:Fin 4)(ne:k≠2):(p3 k).1 (spinLabel false 0)=0:=by
 rw [p3_read]
 fin_cases k <;>simp [qAdvance,shiftB,zOcc,spinLabel,left_read,right_read,aStep,bStep,Finsupp.single_apply] at ne ⊢
lemma unique4(k:Fin 4)(ne:k≠3):(p4 k).1 (spinLabel false 1)=0:=by
 rw [p4_read]
 fin_cases k <;>simp [qAdvance,shiftB,zOcc,spinLabel,left_read,right_read,aStep,bStep,Finsupp.single_apply] at ne ⊢

lemma coeff1:siteCoeff (0:Fin 4) p0 true= -1:=by
 norm_num [siteCoeff,prefixCoeff,p0,phase_left,Fin.prod_univ_succ]
lemma coeff2:siteCoeff (1:Fin 4) p1 true=1:=by
 rw [p1_read]
 norm_num [siteCoeff,prefixCoeff,left_read,phase_left,Fin.prod_univ_succ]
lemma coeff3:siteCoeff (2:Fin 4) p2 false=1:=by
 rw [p2_read]
 norm_num [siteCoeff,prefixCoeff,left_read,phase_right,Fin.prod_univ_succ]
lemma coeff4:siteCoeff (3:Fin 4) p3 false= -1:=by
 rw [p3_read]
 norm_num [siteCoeff,prefixCoeff,left_read,right_read,phase_right,Fin.prod_univ_succ]

theorem actual_fourQ_nonzero_component:wordCoord p4 d4=1:=by
 rw [d4,show p4=move false 1 3 p3 from rfl,
   actual_coordinate_pullback false 1 3 p3 (by rw [p3_read];norm_num [phase_right]) unique4,
   d3,show p3=move false 0 2 p2 from rfl,
   actual_coordinate_pullback false 0 2 p2 (by rw [p2_read];norm_num [phase_right]) unique3,
   d2,show p2=move true 1 1 p1 from rfl,
   actual_coordinate_pullback true 1 1 p1 (by rw [p1_read];norm_num [phase_left]) unique2,
   d1,show p1=move true 0 0 p0 from rfl,
   actual_coordinate_pullback true 0 0 p0 (by norm_num [p0,phase_left]) unique1]
 change siteCoeff 3 p3 false*(siteCoeff 2 p2 false*(siteCoeff 1 p1 true*(siteCoeff 0 p0 true*wordCoord p0 fourPrimary)))=1
 rw [coeff1,coeff2,coeff3,coeff4,fourPrimary,wordCoord_basis,if_pos rfl]
 norm_num

theorem actual_fourQ_nonzero:d4≠0:=by
 intro h
 have E:=actual_fourQ_nonzero_component
 rw [h,map_zero] at E
 norm_num at E

#print axioms actual_fourQ_nonzero_component
#print axioms actual_fourQ_nonzero
end AdS5CFT4.Protected.FourBPS
