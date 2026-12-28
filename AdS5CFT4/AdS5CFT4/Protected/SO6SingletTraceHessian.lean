import AdS5CFT4.Protected.SO6SingletSecondRow
/-! Literal two derivatives of a four-letter single trace in the original
six-flavour polynomial ring. The pair of removed slots leaves two arcs.
Both ordered differentiations are retained, including coincident flavours. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open AdS5CFT4.Perturbative.SO6 (unit)
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev PM(ι:Type*):=Matrix ι ι (P ι)
def mark (a s:F)(i j:ι):PM ι:=if a=s then unit j i else 0

lemma mark_deriv(a b s:F)(i j k l:ι):
 dMatrix a i j (mark b s k l)=0:=by
 apply Matrix.ext
 intro e f
 by_cases H:b=s
 · simp [mark,H,dMatrix,pcolor,unit,Matrix.single_apply,apply_ite]
 · simp [mark,H,dMatrix,pcolor]

lemma dMatrix_add6(a:F)(i j:ι)(X Y:PM ι):
 dMatrix a i j (X+Y)=dMatrix a i j X+dMatrix a i j Y:=by
 ext e f;simp [dMatrix,pcolor]

lemma dMatrix_mark(a s:F)(i j:ι):
 dMatrix a i j (field s)=mark a s i j:=dMatrix_field a s i j

def twoMarks (a b s t:F)(i j k l:ι)(V W:PM ι):P ι:=
 (mark a s i j*V*mark b t k l*W).trace+
 (mark b s k l*V*mark a t i j*W).trace

theorem second_trace_four (a b s t u v:F)(i j k l:ι):
 pcolor a i j (pcolor b k l (tr [s,t,u,v]))=
 twoMarks a b s t i j k l 1 (field u*field v)+
 twoMarks a b s u i j k l (field t) (field v)+
 twoMarks a b v s i j k l 1 (field t*field u)+
 twoMarks a b t u i j k l 1 (field v*field s)+
 twoMarks a b t v i j k l (field u) (field s)+
 twoMarks a b u v i j k l 1 (field s*field t):=by
 unfold tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 rw [dMatrix_trace,dMatrix_trace]
 simp only [dMatrix_mul,dMatrix_add6,dMatrix_mark,mark_deriv,zero_mul,mul_zero,
   add_zero,zero_add,Matrix.trace_add,add_mul,mul_add,twoMarks,mul_one]
 -- Each term is the same original trace after a cyclic rotation.
 simp only [Matrix.mul_assoc]
 -- orient the first mark or first surviving arc by explicit cyclicity.
 have rot (X Y Z W:PM ι):(X*(Y*(Z*W))).trace=(Y*(Z*(W*X))).trace:=by
   rw [Matrix.trace_mul_comm X,show Y* (Z*W)*X=Y*(Z*(W*X)) by simp [Matrix.mul_assoc]]
 rw [rot (field s) (mark b t k l) (mark a u i j) (field v),
     ←rot (mark a v i j) (mark b s k l) (field t) (field u),
     ←rot (mark b v k l) (mark a s i j) (field t) (field u),
     rot (field s) (mark b t k l) (field u) (mark a v i j),
     rot (field s) (mark a t i j) (mark b u k l) (field v),
     rot (field s) (mark a t i j) (field u) (mark b v k l),
     rot (field s) (field t) (mark b u k l) (mark a v i j),
     rot (field t) (mark b u k l) (mark a v i j) (field s),
     rot (field s) (field t) (mark a u i j) (mark b v k l),
     rot (field t) (mark a u i j) (mark b v k l) (field s)]
 ring

#print axioms second_trace_four
end AdS5CFT4.Protected.SixSinglet
