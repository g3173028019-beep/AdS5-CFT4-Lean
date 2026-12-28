import AdS5CFT4.SUSY.ShortRecombineEvenActions

/-! The two extremal su(2|1) corners occupy disjoint
3-dimensional graded support in the actual radial supermatrix
algebra. Their cross graded brackets vanish: in particular the
opposite flavor choices (0,3) are essential for the cross Q-Q
anticommutator. This is not a claim about arbitrary N=4 Q pairs. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS SharedGrading Matrix

theorem cross_corner(side:Bool)(a b:Gen):
 superBracket (grade a) (grade b) (mat side a) (mat (!side) b)=0:=by
 cases side <;>cases a <;>cases b <;>
  norm_num [grade,mat,superBracket,q,s,h,root,ac_formula,partner,raising,
   west,east,ts,fs,sg,jp,jm,tP,tM,fP,fM,diagEntry,
   add_mul,mul_add,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul]

#print axioms cross_corner
end AdS5CFT4.SUSY.Super.Gap
