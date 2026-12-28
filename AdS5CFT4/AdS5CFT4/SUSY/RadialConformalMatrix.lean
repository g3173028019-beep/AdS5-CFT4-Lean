import AdS5CFT4.SUSY.ShortRecombineEvenMatrix
import AdS5CFT4.SUSY.RadialFrame

/-! The actual conformal P,K units of the compact twistor
SO(4,2) algebra used before, with the radial adjoint partner
K† selected by the indefinite compact real form. P transforms
as a (1/2,1/2) under the two actual compact Lorentz spins.
No descendant norms or conformal unitarity inequalities are
assumed here. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialConformal
open Super Super.BPS Super.Gap SharedGrading Matrix
open scoped Matrix

def pmat(i j:Fin 2):SMat:=Matrix.single (tP i) (tM j) 1
def kmat(i j:Fin 2):SMat:= -Matrix.single (tM j) (tP i) 1
def compactAdj(x:SMat):SMat:=(evenM compactH 1)*xᴴ*(evenM compactH 1)
def sgn(i:Fin 2):ℂ:=if i=0 then 1 else -1
def Hpair(i j:Fin 2):SMat:=energy+sgn i • spin false+sgn j • spin true

theorem p_radial_partner(i j:Fin 2):compactAdj (pmat i j)=kmat i j:=by
 ext a b
 rcases a with (a|a)|a <;>rcases b with (b|b)|b <;>
 simp [compactAdj,pmat,kmat,evenM,compactH,tP,tM,Matrix.conjTranspose_apply,Matrix.mul_apply,
   Fintype.sum_sum_type,Matrix.fromBlocks,Matrix.single,Matrix.one_apply,Fin.sum_univ_two,
   Fin.sum_univ_four] <;>split_ifs <;>simp_all
 fin_cases a <;>simp_all

lemma east_spin_matrix:
 spin false=(1/2:ℂ) • (diagEntry (tP 0)-diagEntry (tP 1)):=by
 change (1/2:ℂ) • (ac (east 0)-ac (east 1))=_
 rw [ac_formula,ac_formula]
 change (1/2:ℂ) • ((1:ℂ) • (diagEntry (tP 0)+diagEntry (fM 1))-
  (1:ℂ) • (diagEntry (tP 1)+diagEntry (fM 1)))=_
 module

lemma west_spin_matrix:
 spin true=(1/2:ℂ) • (-diagEntry (tM 0)+diagEntry (tM 1)):=by
 change (1/2:ℂ) • (ac (west 0)-ac (west 1))=_
 rw [ac_formula,ac_formula]
 change (1/2:ℂ) • ((-1:ℂ) • (diagEntry (tM 0)+diagEntry (fP 0))-
  (-1:ℂ) • (diagEntry (tM 1)+diagEntry (fP 0)))=_
 module

theorem diagonal_read(i j:Fin 2):
 diagEntry (tP i)-diagEntry (tM j)=Hpair i j:=by
 unfold Hpair
 rw [east_spin_matrix,west_spin_matrix,energy,Fin.sum_univ_two]
 fin_cases i <;>fin_cases j
 · change diagEntry (tP 0)-diagEntry (tM 0)=
    (1/2:ℂ) • ((diagEntry (tP 0)-diagEntry (tM 0))+(diagEntry (tP 1)-diagEntry (tM 1)))+
    (1:ℂ) • ((1/2:ℂ) • (diagEntry (tP 0)-diagEntry (tP 1)))+
    (1:ℂ) • ((1/2:ℂ) • (-diagEntry (tM 0)+diagEntry (tM 1)))
   module
 · change diagEntry (tP 0)-diagEntry (tM 1)=
    (1/2:ℂ) • ((diagEntry (tP 0)-diagEntry (tM 0))+(diagEntry (tP 1)-diagEntry (tM 1)))+
    (1:ℂ) • ((1/2:ℂ) • (diagEntry (tP 0)-diagEntry (tP 1)))+
    (-1:ℂ) • ((1/2:ℂ) • (-diagEntry (tM 0)+diagEntry (tM 1)))
   module
 · change diagEntry (tP 1)-diagEntry (tM 0)=
    (1/2:ℂ) • ((diagEntry (tP 0)-diagEntry (tM 0))+(diagEntry (tP 1)-diagEntry (tM 1)))+
    (-1:ℂ) • ((1/2:ℂ) • (diagEntry (tP 0)-diagEntry (tP 1)))+
    (1:ℂ) • ((1/2:ℂ) • (-diagEntry (tM 0)+diagEntry (tM 1)))
   module
 · change diagEntry (tP 1)-diagEntry (tM 1)=
    (1/2:ℂ) • ((diagEntry (tP 0)-diagEntry (tM 0))+(diagEntry (tP 1)-diagEntry (tM 1)))+
    (-1:ℂ) • ((1/2:ℂ) • (diagEntry (tP 0)-diagEntry (tP 1)))+
    (-1:ℂ) • ((1/2:ℂ) • (-diagEntry (tM 0)+diagEntry (tM 1)))
   module

def KPterm(i j a b:Fin 2):SMat:=
 if i=a then
   if j=b then Hpair i j else if j=0 then jm true else jp true
 else if j=b then if i=0 then jm false else jp false else 0

theorem kp_bracket(i j a b:Fin 2):
 superBracket false false (kmat i j) (pmat a b)=KPterm i j a b:=by
 by_cases ha:i=a
 · subst a
   by_cases hb:j=b
   · subst b
     rw [KPterm,if_pos rfl,if_pos rfl,←diagonal_read]
     norm_num [superBracket,kmat,pmat,tP,tM,diagEntry,Matrix.neg_mul,Matrix.mul_neg]
     abel
   · fin_cases j <;>fin_cases b <;> norm_num at hb <;>
     norm_num [superBracket,kmat,pmat,KPterm,jp,jm,tP,tM,Matrix.neg_mul,Matrix.mul_neg]
 · by_cases hb:j=b
   · subst b
     fin_cases i <;>fin_cases a <;> norm_num at ha <;>
      norm_num [superBracket,kmat,pmat,KPterm,jp,jm,tP,tM,Matrix.neg_mul,Matrix.mul_neg]
   · norm_num [superBracket,kmat,pmat,KPterm,ha,hb,Ne.symm hb,tP,tM,Matrix.neg_mul,Matrix.mul_neg]

theorem k_least(side:Bool)(i j:Fin 2):
 superBracket false false (kmat i j) (jm side)=
 if side then (if j=1 then kmat i 0 else 0)
 else (if i=1 then kmat 0 j else 0):=by
 cases side <;>fin_cases i <;>fin_cases j <;>
  norm_num [kmat,jm,superBracket,tP,tM,Matrix.neg_mul,Matrix.mul_neg]

theorem p_spin_raise(side:Bool)(i j:Fin 2):
 superBracket false false (jp side) (pmat i j)=
 if side then (if j=1 then pmat i 0 else 0)
 else (if i=1 then pmat 0 j else 0):=by
 cases side <;>fin_cases i <;>fin_cases j <;>
  norm_num [pmat,jp,superBracket,tP,tM,Matrix.neg_mul,Matrix.mul_neg]

theorem energy_L(side:Bool):
 superBracket false false energy (jm side)=0:=by
 cases side <;>
 norm_num [energy,jm,superBracket,tP,tM,diagEntry,Fin.sum_univ_two,
   add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.neg_mul,Matrix.mul_neg]
theorem energy_P(i j:Fin 2):
 superBracket false false energy (pmat i j)=pmat i j:=by
 fin_cases i <;>fin_cases j <;>
 norm_num [energy,pmat,superBracket,tP,tM,diagEntry,Fin.sum_univ_two,
   add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.neg_mul,Matrix.mul_neg] <;>ext a b <;>simp [Matrix.single] <;>split_ifs <;>norm_num
theorem spin_L(side t:Bool):
 superBracket false false (spin side) (jm t)=if side=t then -jm t else 0:=by
 cases side <;>cases t <;>
 norm_num [spin,h,root,ac_formula,jm,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,
   add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.neg_mul,Matrix.mul_neg] <;>ext a b <;>simp [Matrix.single] <;>split_ifs <;>norm_num
theorem spin_P(side:Bool)(i j:Fin 2):
 superBracket false false (spin side) (pmat i j)=
 (sgn (if side then j else i)/2) • pmat i j:=by
 cases side <;>fin_cases i <;>fin_cases j <;>
 norm_num [spin,h,root,ac_formula,pmat,sgn,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,
   add_mul,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.neg_mul,Matrix.mul_neg] <;>
 ext a b <;>simp [Matrix.single] <;>split_ifs <;>norm_num

theorem JL_same(side:Bool):
 superBracket false false (jp side) (jm side)=(2:ℂ) • spin side:=by
 rw [jp_jm,spin,smul_smul]
 norm_num
theorem JL_other(side:Bool):
 superBracket false false (jp side) (jm (!side))=0:=by
 cases side <;>norm_num [jp,jm,superBracket,tP,tM,Matrix.neg_mul,Matrix.mul_neg]
theorem two_L_comm:
 superBracket false false (jm false) (jm true)=0:=by
 norm_num [jm,superBracket,tP,tM,Matrix.neg_mul,Matrix.mul_neg]

#print axioms p_radial_partner
#print axioms kp_bracket
#print axioms k_least
#print axioms p_spin_raise
#print axioms energy_P
#print axioms spin_L
#print axioms spin_P
#print axioms JL_same
#print axioms JL_other
#print axioms two_L_comm
end AdS5CFT4.SUSY.RadialConformal
