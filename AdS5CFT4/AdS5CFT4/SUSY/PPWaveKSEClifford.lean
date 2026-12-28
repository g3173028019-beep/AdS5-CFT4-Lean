import AdS5CFT4.SUSY.DyonChiral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Actual complexified Lorentz Clifford frame for the Penrose
maximally supersymmetric IIB plane wave. Source BFHP
hep-th/0110242, §4. The source cross term is +2du dv where
u=x^- of BFHP=x⁺ of the Penrose project, v=−x⁻ of that project.
First A-transverse axis is reflected to turn the independently
measured physical S-minus-A flux into source plus-plus.
Chirality remains the original physical orientation. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon Real
abbrev Trans:=Fin 4⊕Fin 4
def aid(i:Fin 4):I10:=Sum.inl (![1,2,3,4] i:Fin 5)
def sid(i:Fin 4):I10:=Sum.inr (![0,1,2,3] i:Fin 5)
abbrev timeId:I10:=Sum.inl 0
abbrev circleId:I10:=Sum.inr 4
def tid(i:Trans):I10:=Sum.elim aid sid i
def trSign(i:Trans):ℂ:=if i=Sum.inl 0 then -1 else 1
def Tr(i:Trans):M32:=trSign i • g10 (tid i)
def Lplus:M32:=((Real.sqrt 2:ℂ)⁻¹) • (g10 timeId+g10 circleId)
def Lminus:M32:=((Real.sqrt 2:ℂ)⁻¹) • (-g10 timeId+g10 circleId)
lemma T_sq:g10 timeId*g10 timeId= -(1:M32):=by rw [g10_sq];norm_num [sig10]
lemma Z_sq:g10 circleId*g10 circleId=1:=by rw [g10_sq];norm_num [sig10]
lemma TZ:g10 timeId*g10 circleId= -(g10 circleId*g10 timeId):=g10_anti (by decide)
lemma ZT:g10 circleId*g10 timeId= -(g10 timeId*g10 circleId):=g10_anti (by decide)
lemma rootSq:(Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2:=by
 exact_mod_cast (show Real.sqrt 2*Real.sqrt 2=2 by rw [←pow_two,Real.sq_sqrt (by norm_num)])
lemma root_ne:(Real.sqrt 2:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'
lemma plus_nil:Lplus*Lplus=0:=by
 unfold Lplus
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show (g10 timeId+g10 circleId)*(g10 timeId+g10 circleId)=0 by
  rw [add_mul,mul_add,mul_add,T_sq,Z_sq,TZ];abel,smul_zero]
lemma minus_nil:Lminus*Lminus=0:=by
 unfold Lminus
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show (-g10 timeId+g10 circleId)*(-g10 timeId+g10 circleId)=0 by
  simp only [add_mul,mul_add,neg_mul,mul_neg,neg_neg,T_sq,Z_sq,TZ];abel,smul_zero]
lemma null_cross:Lplus*Lminus+Lminus*Lplus=(2:ℂ) • (1:M32):=by
 unfold Lplus Lminus
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [←smul_add]
 have E:(g10 timeId+g10 circleId)*(-g10 timeId+g10 circleId)+
  (-g10 timeId+g10 circleId)*(g10 timeId+g10 circleId)=(4:ℂ) • (1:M32):=by
  simp only [add_mul,mul_add,neg_mul,mul_neg,neg_neg,T_sq,Z_sq]
  module
 rw [E,smul_smul]
 congr 1
 field_simp [root_ne]
 linear_combination -2*rootSq
lemma tid_ne_T(i:Trans):tid i≠timeId:=by rcases i with i|i <;>fin_cases i <;>decide
lemma tid_ne_Z(i:Trans):tid i≠circleId:=by rcases i with i|i <;>fin_cases i <;>decide
lemma tid_inj:Function.Injective tid:=by
 intro i j H
 rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>simp [tid,aid,sid] at H ⊢
lemma sign_sq(i:Trans):trSign i*trSign i=1:=by unfold trSign;split_ifs <;>norm_num
lemma Tr_sq(i:Trans):Tr i*Tr i=1:=by
 unfold Tr
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,sign_sq,g10_sq]
 simp [sig10,tid_ne_T]
lemma Tr_anti(i j:Trans)(h:i≠j):Tr i*Tr j= -(Tr j*Tr i):=by
 unfold Tr
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,g10_anti (fun H=>h (tid_inj H)),smul_neg,mul_comm (trSign i) (trSign j)]
lemma plus_tr(i:Trans):Lplus*Tr i= -(Tr i*Lplus):=by
 unfold Lplus Tr
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,
  g10_anti (tid_ne_T i).symm,g10_anti (tid_ne_Z i).symm]
 module
lemma minus_tr(i:Trans):Lminus*Tr i= -(Tr i*Lminus):=by
 unfold Lminus Tr
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,neg_mul,mul_neg,
  g10_anti (tid_ne_T i).symm,g10_anti (tid_ne_Z i).symm]
 module
#print axioms plus_nil
#print axioms null_cross
#print axioms Tr_sq
#print axioms plus_tr
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
