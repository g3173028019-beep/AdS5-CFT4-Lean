import AdS5CFT4.SUSY.ShortRecombineFullSMatrix

/-! The special conformal lowering generators and all
remaining compact positive roots on the actual extremal
Q doublet. These are matrix commutators in the compact
radial supermatrix carrier. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS SharedGrading Matrix

def Kgen(i j:Fin 2):SMat:=Matrix.single (tM i) (tP j) 1
def upperR(i j:Fin 4):SMat:=Matrix.single (.inr i) (.inr j) 1

theorem k_from_s(i j:Fin 2)(f:Fin 4):
 superBracket true true (sAll true i f) (sAll false j f)=Kgen i j:=by
 norm_num [sAll,Kgen,superBracket,tP,tM]

theorem upperR_q(side:Bool)(i j:Fin 4)(h:i<j)(a:Fin 2):
 superBracket false true (upperR i j) (q side a)=0:=by
 cases side <;>fin_cases i <;>fin_cases j <;>
  norm_num at h <;>
  norm_num [upperR,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]

theorem upperR_l(side:Bool)(i j:Fin 4):
 superBracket false false (upperR i j) (jm side)=0:=by
 cases side <;>norm_num [upperR,jm,superBracket,tP,tM,Matrix.smul_mul,Matrix.mul_smul]

theorem opposite_jp_q(side:Bool)(a:Fin 2):
 superBracket false true (jp (!side)) (q side a)=0:=by
 cases side <;>
 norm_num [jp,q,root,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,Matrix.mul_smul,Matrix.smul_mul]

theorem opposite_jp_l(side:Bool):
 superBracket false false (jp (!side)) (jm side)=0:=by
 cases side <;>norm_num [jp,jm,superBracket,tP,tM,Matrix.smul_mul,Matrix.mul_smul]

theorem flavor_one_not_extremal(side:Bool):(1:Fin 4)≠extremalFlavor side:=by
 cases side <;>norm_num [extremalFlavor]

#print axioms k_from_s
#print axioms upperR_q
#print axioms upperR_l
#print axioms opposite_jp_q
#print axioms opposite_jp_l
#print axioms flavor_one_not_extremal
end AdS5CFT4.SUSY.Super.Gap
