import AdS5CFT4.SUSY.ShortRecombineWeights

/-! All sixteen actual lowering odd roots of the compact
supermatrix PS(U) algebra. The extremal flavor on each
side is the one selected by the previously verified long
unitarity wall. The other S actions couple only to upper
SU(4) roots (or vanish). -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS SharedGrading Matrix

def extremalFlavor(side:Bool):Fin 4:=if side then 0 else 3
def sAll(side:Bool)(i:Fin 2)(f:Fin 4):SMat:=
 if side then Matrix.single (tM i) (.inr f) 1
 else Matrix.single (.inr f) (tP i) 1
def rRaise(side:Bool)(f:Fin 4):SMat:=
 if side then -Matrix.single (.inr (0:Fin 4)) (.inr f) 1
 else Matrix.single (.inr f) (.inr (3:Fin 4)) 1

theorem selected_sAll(side:Bool)(i:Fin 2):
 sAll side i (extremalFlavor side)=s side i:=by
 cases side <;>norm_num [sAll,extremalFlavor,s,root,partner,raising,west,east,ts,fs,sg,fP,fM]

/-- For a non-extremal flavor this is an actual strictly
upper R root, with the antisymmetry sign on the west. -/
theorem rRaise_upper(side:Bool)(f:Fin 4)(h:f≠extremalFlavor side):
 ∃i j:Fin 4,i<j∧
 (rRaise side f=Matrix.single (.inr i) (.inr j) 1∨
  rRaise side f= -Matrix.single (.inr i) (.inr j) 1):=by
 cases side
 · refine ⟨f,3,?_,Or.inl rfl⟩
   simp [extremalFlavor] at h
   omega
 · refine ⟨0,f,?_,Or.inr rfl⟩
   simp [extremalFlavor] at h
   omega

theorem other_s_q(side:Bool)(i j:Fin 2)(f:Fin 4):
 superBracket true true (sAll (!side) i f) (q side j)=0:=by
 cases side <;>norm_num [sAll,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]
theorem same_s_q(side:Bool)(i j:Fin 2)(f:Fin 4)(h:f≠extremalFlavor side):
 superBracket true true (sAll side i f) (q side j)=
 if i=j then rRaise side f else 0:=by
 cases side <;> fin_cases f <;>fin_cases i <;>fin_cases j <;>
  norm_num [extremalFlavor] at h <;>
  norm_num [sAll,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,rRaise,extremalFlavor,Matrix.mul_smul,Matrix.smul_mul]

theorem other_s_l(side:Bool)(i:Fin 2)(f:Fin 4):
 superBracket true false (sAll (!side) i f) (jm side)=0:=by
 cases side <;>norm_num [sAll,jm,superBracket,tP,tM,Matrix.mul_smul,Matrix.smul_mul]
theorem same_s_l(side:Bool)(i:Fin 2)(f:Fin 4):
 superBracket true false (sAll side i f) (jm side)=
 if i=1 then sAll side 0 f else 0:=by
 cases side <;>fin_cases i <;>
  norm_num [sAll,jm,superBracket,tP,tM,Matrix.mul_smul,Matrix.smul_mul]

theorem rRaise_q(side:Bool)(i:Fin 2)(f:Fin 4)(h:f≠extremalFlavor side):
 superBracket false true (rRaise side f) (q side i)=0:=by
 cases side <;>fin_cases f <;>
  norm_num [extremalFlavor] at h <;>
  norm_num [rRaise,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,extremalFlavor,Matrix.mul_smul,Matrix.smul_mul]

theorem rRaise_l(side:Bool)(f:Fin 4):
 superBracket false false (rRaise side f) (jm side)=0:=by
 cases side <;>norm_num [rRaise,jm,superBracket,tP,tM,Matrix.mul_smul,Matrix.smul_mul]

#print axioms selected_sAll
#print axioms rRaise_upper
#print axioms other_s_q
#print axioms same_s_q
#print axioms other_s_l
#print axioms same_s_l
#print axioms rRaise_q
#print axioms rRaise_l
end AdS5CFT4.SUSY.Super.Gap
