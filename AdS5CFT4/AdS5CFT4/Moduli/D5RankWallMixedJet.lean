import Mathlib
noncomputable section
open Matrix
namespace AdS5CFT4.Moduli.D5RankWallMixed
abbrev Mat:=Matrix (Fin 6) (Fin 6) ℝ
abbrev P:=Fin 6→ℝ
abbrev H:=Fin 8→ℝ
def c(q:ℝ):ℝ:=1+q^2
lemma cp(q:ℝ):0<c q:=by unfold c;positivity
def base(q:ℝ):Mat:=!![-1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,0,0,0;0,0,0,c q,0,0;0,0,0,0,1,q;0,0,0,0,-q,1]
def inv(q:ℝ):Mat:=!![-1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,0,0,0;0,0,0,1/c q,0,0;0,0,0,0,1/c q,-q/c q;0,0,0,0,q/c q,1/c q]
theorem actual_inverse(q:ℝ):(base q)⁻¹=inv q:=by
  apply Matrix.inv_eq_right_inv
  ext i j;fin_cases i <;>fin_cases j <;>
   norm_num [base,inv,Matrix.mul_apply,Fin.sum_univ_six,Matrix.one_apply] <;>
   field_simp [(cp q).ne'] <;>simp [c] <;>ring
/-- Actual graph-linear and graph-quadratic coefficients in the adapted frame.
The coordinate radial index is 3, angular components p_a=d_a chi/z. -/
def graph1(q:ℝ)(p:P):Mat:=!![0,0,0,q*p 0,0,0;0,0,0,q*p 1,0,0;0,0,0,q*p 2,0,0;
 q*p 0,q*p 1,q*p 2,2*q*p 3,q*p 4,q*p 5;0,0,0,q*p 4,0,0;0,0,0,q*p 5,0,0]
def graph2(p:P):Mat:=Matrix.vecMulVec p p
def gauge1(h:H)(w:ℝ):Mat:=!![0,0,0,0,h 0,h 1;0,0,0,0,h 2,h 3;0,0,0,0,h 4,h 5;0,0,0,0,h 6,h 7;
 -h 0,-h 2,-h 4,-h 6,0,w;-h 1,-h 3,-h 5,-h 7,-w,0]
def G(q:ℝ)(p:P):Mat:=!![0,0,0,-q*p 0,0,0;0,0,0,q*p 1,0,0;0,0,0,q*p 2,0,0;
 q*p 0/c q,q*p 1/c q,q*p 2/c q,2*q*p 3/c q,q*p 4/c q,q*p 5/c q;
 0,0,0,q*(p 4-q*p 5)/c q,0,0;0,0,0,q*(q*p 4+p 5)/c q,0,0]
def F(q:ℝ)(h:H)(w:ℝ):Mat:=!![0,0,0,0,-h 0,-h 1;0,0,0,0,h 2,h 3;0,0,0,0,h 4,h 5;
 0,0,0,0,h 6/c q,h 7/c q;
 (-h 0+q*h 1)/c q,(-h 2+q*h 3)/c q,(-h 4+q*h 5)/c q,(-h 6+q*h 7)/c q,q*w/c q,w/c q;
 (-q*h 0-h 1)/c q,(-q*h 2-h 3)/c q,(-q*h 4-h 5)/c q,(-q*h 6-h 7)/c q,-w/c q,q*w/c q]
theorem actual_G(q:ℝ)(p:P):inv q*graph1 q p=G q p:=by
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [inv,graph1,G,Matrix.mul_apply,Fin.sum_univ_six] <;>ring
theorem actual_F(q:ℝ)(h:H)(w:ℝ):inv q*gauge1 h w=F q h w:=by
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [inv,gauge1,F,Matrix.mul_apply,Fin.sum_univ_six] <;>ring
def pn(q:ℝ)(p:P):ℝ:=-(p 0)^2+(p 1)^2+(p 2)^2+((p 3)^2+(p 4)^2+(p 5)^2)/c q
def hn(q:ℝ)(h:H):ℝ:=-(h 0)^2-(h 1)^2+(h 2)^2+(h 3)^2+(h 4)^2+(h 5)^2+((h 6)^2+(h 7)^2)/c q
lemma trG(q:ℝ)(p:P):trace (G q p)=2*q*p 3/c q:=by norm_num [G,Matrix.trace,Matrix.diag,Fin.sum_univ_six] <;>ring
lemma trF(q:ℝ)(h:H)(w:ℝ):trace (F q h w)=2*q*w/c q:=by
 norm_num [F,Matrix.trace,Matrix.diag,Fin.sum_univ_six] <;>ring
lemma trGraph2(q:ℝ)(p:P):trace (inv q*graph2 p)=pn q p:=by
 norm_num [inv,graph2,pn,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_six] <;>ring
lemma trGG(q:ℝ)(p:P):trace (G q p*G q p)=2*q^2*((p 3)^2/(c q)^2+pn q p/c q):=by
 norm_num [G,pn,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_six]
 field_simp [(cp q).ne'] <;>ring
lemma trFF(q:ℝ)(h:H)(w:ℝ):trace (F q h w*F q h w)=-2*hn q h/c q+2*(q^2-1)*w^2/(c q)^2:=by
 norm_num [F,hn,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_six]
 field_simp [(cp q).ne'] <;>ring
lemma trGF(q:ℝ)(p:P)(h:H)(w:ℝ):trace (G q p*F q h w)=2*q^2*(p 4*h 7-p 5*h 6)/(c q)^2:=by
 norm_num [G,F,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_six]
 field_simp [(cp q).ne'] <;>ring
/-- Standard sqrt determinant expansion with literal jets and unperturbed
frame density c (coordinate z^-4 and sphere measure are separate). -/
def qDBI(q:ℝ)(p:P)(h:H)(w:ℝ):ℝ:=
 let A:=inv q*(graph1 q p+gauge1 h w)
 c q*(trace (inv q*graph2 p)/2+(trace A)^2/8-trace (A*A)/4)
def wedge(p:P)(h:H)(w:ℝ):ℝ:=p 3*w-p 4*h 7+p 5*h 6
/-- Original C4 pullback wedged with f in the oriented calibrated graph. -/
theorem actual_quad(q:ℝ)(p:P)(h:H)(w:ℝ):
 qDBI q p h w-wedge p h w=(pn q p+hn q h+w^2/c q)/2-wedge p h w/c q:=by
 unfold qDBI
 simp only [Matrix.mul_add]
 rw [actual_G,actual_F]
 simp only [Matrix.add_mul,Matrix.mul_add,trace_add]
 rw [trace_mul_comm (F q h w) (G q p),trGraph2,trG,trF,trGG,trFF,trGF]
 unfold wedge
 field_simp [(cp q).ne']
 simp [c] <;>ring
#print axioms actual_inverse
#print axioms actual_G
#print axioms actual_F
#print axioms actual_quad
end AdS5CFT4.Moduli.D5RankWallMixed
