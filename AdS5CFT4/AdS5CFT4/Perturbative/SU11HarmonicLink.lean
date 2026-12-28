import AdS5CFT4.Perturbative.HarmonicFullAction
/-! # Four-constituent restriction of the measured harmonic one-loop operator.
Physical letters Z=c₂c₃, Ψ=a₀c₃ carry two units of the oscillator central
charge before subtraction. Evaluate the actual six transported assignments.
The fermionic exchange sign is inside the exterior algebra, not inserted
into an auxiliary spin model. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut
open Complex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
abbrev C (s:Bool) (j:Fin 4):Graded:=create (s,Species.c j)
abbrev A (s:Bool):Graded:=create (s,Species.a 0)
theorem c_swap (s t:Bool) (i j:Fin 4):C s i*C t j= -(C t j*C s i):=by
  have H:=fermion_swap s t i j
  simp only [val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at H
  rw [eq_neg_iff_add_eq_zero];exact H
theorem c_swap_tail (s t:Bool) (i j:Fin 4) (v:Graded):C s i*(C t j*v)= -(C t j*(C s i*v)):=by
  rw [←mul_assoc,c_swap s t i j,neg_mul,mul_assoc]
theorem c_sq (s:Bool) (i:Fin 4):C s i*C s i=0:=by
  simpa only [val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using repeated s i
theorem a_comm (s:Bool) (v:Leg):A s*create v=create v*A s:=boson_commute s 0 v
def word4 (a b c d:Species) (p q r s:Bool):List Leg:=[(p,a),(q,b),(r,c),(s,d)]
theorem exact_four (a b c d:Species)
    (Wa:charge a=1) (Wb:charge b=1) (Wc:charge c=1) (Wd:charge d=1):
    action (word4 a b c d false false true true)=
      (3/2:ℂ) • val (word4 a b c d false false true true)
      -(1/2:ℂ) • val (word4 a b c d true true false false)
      +(1/2:ℂ) • (val (word4 a b c d false true false true)+val (word4 a b c d false true true false)
        +val (word4 a b c d true false false true)+val (word4 a b c d true false true false)):=by
  classical
  norm_num [action,choices,word4,physical,siteCharge,Wa,Wb,Wc,Wd,reassign,leftMoves,rightMoves,stay,
    angularCoeff,harmonic,Finset.sum_range_succ,List.zip_cons_cons,←Algebra.smul_def]
  split_ifs with T
  · exact False.elim ((T.1 c).1 rfl)
  · module
def Z (s:Bool):Graded:=C s 2*C s 3
def Ψ (s:Bool):Graded:=A s*C s 3
-- Independent individual reordering moves in the measured exterior algebra.
theorem duplicate_tail (s:Bool) (i:Fin 4) (v:Graded)
    (H:C s i*v= -(v*C s i)):C s i*(v*C s i)=0:=by
  rw [←mul_assoc,H,neg_mul,mul_assoc,c_sq,mul_zero,neg_zero]
theorem ccycle (s t:Bool) (i j k:Fin 4):
    C s i*(C t j*C t k)=C t j*(C t k*C s i):=by
  rw [←mul_assoc,c_swap s t i j,neg_mul,mul_assoc,c_swap s t i k,mul_neg,neg_neg]
theorem action_ZZ:action (word4 (.c 2) (.c 3) (.c 2) (.c 3) false false true true)=0:=by
  rw [exact_four _ _ _ _ rfl rfl rfl rfl]
  simp only [word4,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have D1:C false 2*(C true 3*(C false 2*C true 3))=0:=by
    rw [c_swap_tail true false 3 2,c_sq,mul_zero];simp
  have D2:C true 2*(C false 3*(C true 2*C false 3))=0:=by
    rw [c_swap_tail false true 3 2,c_sq,mul_zero];simp
  have E1:C false 2*(C true 3*(C true 2*C false 3))=
      -(C false 2*(C false 3*(C true 2*C true 3))):=by
    rw [c_swap true false 2 3,mul_neg,mul_neg,c_swap_tail true false 3 3,mul_neg,neg_neg,
      c_swap true true 3 2,mul_neg,mul_neg]
  have E2:C true 2*(C false 3*(C false 2*C true 3))=
      -(C false 2*(C false 3*(C true 2*C true 3))):=by
    rw [c_swap_tail false false 3 2,mul_neg,c_swap_tail true false 2 2,neg_neg,
      c_swap_tail true false 2 3,mul_neg]
  have E3:C true 2*(C true 3*(C false 2*C false 3))=
      C false 2*(C false 3*(C true 2*C true 3)):=by
    rw [c_swap_tail true false 3 2,mul_neg,c_swap_tail true false 2 2,neg_neg,
      c_swap true false 3 3,mul_neg,mul_neg,c_swap_tail true false 2 3,mul_neg,neg_neg]
  rw [D1,D2,E1,E2,E3]
  module
theorem a_to_left (s t:Bool) (i:Fin 4) (v:Graded):
    C t i*(A s*v)=A s*(C t i*v):=by
  rw [←mul_assoc,←a_comm s (t,Species.c i),mul_assoc]
theorem a_to_right (s t:Bool) (i:Fin 4) (v:Graded):
    A s*(C t i*v)=C t i*(A s*v):=(a_to_left s t i v).symm
theorem aa_comm (s t:Bool) (v:Graded):A s*(A t*v)=A t*(A s*v):=by
  rw [←mul_assoc,a_comm s (t,Species.a 0),mul_assoc]
theorem repeat_boson_middle (s t:Bool) (i:Fin 4):C t i*(A s*C t i)=0:=by
  rw [←mul_assoc,←a_comm s (t,Species.c i),mul_assoc,c_sq,mul_zero]
theorem action_Zpsi:action (word4 (.c 2) (.c 3) (.a 0) (.c 3) false false true true)=
    Z false*Ψ true-Ψ false*Z true:=by
  rw [exact_four _ _ _ _ rfl rfl rfl rfl]
  simp only [word4,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Z,Ψ,mul_assoc]
  have D1:C false 2*(C true 3*(A false*C true 3))=0:=by rw [repeat_boson_middle,mul_zero]
  have D2:C true 2*(C false 3*(A true*C false 3))=0:=by rw [repeat_boson_middle,mul_zero]
  have E1:C false 2*(C true 3*(A true*C false 3))=
      -(C false 2*(C false 3*(A true*C true 3))):=by
    rw [a_to_left,c_swap true false 3 3,mul_neg,mul_neg,a_to_right]
  have E2:C true 2*(C false 3*(A false*C true 3))=
      -(A false*(C false 3*(C true 2*C true 3))):=by
    rw [a_to_left,a_to_left,c_swap_tail true false 2 3,mul_neg]
  have E3:C true 2*(C true 3*(A false*C false 3))=
      A false*(C false 3*(C true 2*C true 3)):=by
    rw [a_to_left,a_to_left,←ccycle false true 3 2 3]
  rw [D1,D2,E1,E2,E3];module
theorem action_psipsi:action (word4 (.a 0) (.c 3) (.a 0) (.c 3) false false true true)=
    (2:ℂ) • (Ψ false*Ψ true):=by
  rw [exact_four _ _ _ _ rfl rfl rfl rfl]
  simp only [word4,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Ψ,mul_assoc]
  have D1:A false*(C true 3*(A false*C true 3))=0:=by rw [repeat_boson_middle,mul_zero]
  have D2:A true*(C false 3*(A true*C false 3))=0:=by rw [repeat_boson_middle,mul_zero]
  have E1:A false*(C true 3*(A true*C false 3))=
      -(A false*(C false 3*(A true*C true 3))):=by
    rw [a_to_left,c_swap true false 3 3,mul_neg,mul_neg,a_to_right]
  have E2:A true*(C false 3*(A false*C true 3))=
      A false*(C false 3*(A true*C true 3)):=by
    rw [a_to_left,aa_comm,a_to_right]
  have E3:A true*(C true 3*(A false*C false 3))=
      -(A false*(C false 3*(A true*C true 3))):=by
    rw [a_to_left,aa_comm,c_swap true false 3 3,mul_neg,mul_neg,a_to_right]
  rw [D1,D2,E1,E2,E3];module
theorem action_psiZ:action (word4 (.a 0) (.c 3) (.c 2) (.c 3) false false true true)=
    Ψ false*Z true-Z false*Ψ true:=by
  rw [exact_four _ _ _ _ rfl rfl rfl rfl]
  simp only [word4,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Z,Ψ,mul_assoc]
  have D1:A false*(C true 3*(C false 2*C true 3))=0:=by
    rw [duplicate_tail _ _ _ (c_swap true false 3 2),mul_zero]
  have D2:A true*(C false 3*(C true 2*C false 3))=0:=by
    rw [duplicate_tail _ _ _ (c_swap false true 3 2),mul_zero]
  have E1:A false*(C true 3*(C true 2*C false 3))=
      -(A false*(C false 3*(C true 2*C true 3))):=by
    rw [c_swap true false 2 3,mul_neg,mul_neg,c_swap_tail true false 3 3,mul_neg,neg_neg,
      c_swap true true 3 2,mul_neg,mul_neg]
  have E2:A true*(C false 3*(C false 2*C true 3))=
      -(C false 2*(C false 3*(A true*C true 3))):=by
    rw [c_swap_tail false false 3 2,mul_neg,a_to_right,a_to_right]
  have E3:A true*(C true 3*(C false 2*C false 3))=
      C false 2*(C false 3*(A true*C true 3)):=by
    rw [ccycle true false 3 2 3,a_to_right,a_to_right]
  rw [D1,D2,E1,E2,E3];module
end AdS5CFT4.Perturbative.HarmonicCut
#print axioms AdS5CFT4.Perturbative.HarmonicCut.exact_four
#print axioms AdS5CFT4.Perturbative.HarmonicCut.action_ZZ

#print axioms AdS5CFT4.Perturbative.HarmonicCut.action_Zpsi
#print axioms AdS5CFT4.Perturbative.HarmonicCut.action_psiZ
#print axioms AdS5CFT4.Perturbative.HarmonicCut.action_psipsi
