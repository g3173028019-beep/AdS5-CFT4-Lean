import AdS5CFT4.Protected.GiantDoubleWordJoint
import AdS5CFT4.Protected.GiantDoubleMarkedDirection
/-! The literal maximal giant with two open words (AB,C) and
(AC,B), not merely a rank-two minor covariance model:
evaluation of every packet is actual matrix multiplication, and
the original double-mark determinant derivative is evaluated at
these very independent-flavor words, including singular Z. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MvPolynomial Matrix
open scoped Classical
variable {N:ℕ}

def wMat(y:WEdge N→ℂ)(a:Fin 3):Matrix (I N) (I N) ℂ:=Matrix.of (fun i j=>y (a,(i,j)))
def entriesOf(M:Matrix (I N) (I N) ℂ):Entries N:=fun e=>M e.1 e.2
def qWords(p:PairE N):WP N:=qPacket p.1 p.2
def rWords(p:PairE N):WP N:=rPacket p.1 p.2

theorem read_qWords(y:WEdge N→ℂ)(e f:Exterior.Edge N):
 eval y (qPacket e f)=entriesOf (wMat y 0*wMat y 1) e*entriesOf (wMat y 2) f:=by
 unfold qPacket lineWord paint wMat entriesOf
 simp only [map_sum,map_prod,eval_X,Fin.prod_univ_succ,Fin.prod_univ_zero,
   Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,Matrix.mul_apply,Matrix.of_apply]
 rw [sum_mul]
 apply sum_congr rfl
 intro g _
 norm_num [map_mul,eval_X] <;> ring

theorem read_rWords(y:WEdge N→ℂ)(e f:Exterior.Edge N):
 eval y (rPacket e f)=entriesOf (wMat y 0*wMat y 2) e*entriesOf (wMat y 1) f:=by
 unfold rPacket lineWord paint wMat entriesOf
 simp only [map_sum,map_prod,eval_X,Fin.prod_univ_succ,Fin.prod_univ_zero,
   Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,Matrix.mul_apply,Matrix.of_apply]
 rw [sum_mul]
 apply sum_congr rfl
 intro g _
 norm_num [map_mul,eval_X] <;> ring

theorem actual_two_open_words(z:Carrier N):
 doubleMarked qWords z=
 deriv (fun s:ℂ=>deriv (fun t:ℂ=>
  (actualMatrix (fun e=>z.1 e+s*entriesOf (wMat z.2 2) e+t*entriesOf (wMat z.2 0*wMat z.2 1) e)).det) 0) 0∧
 doubleMarked rWords z=
 deriv (fun s:ℂ=>deriv (fun t:ℂ=>
  (actualMatrix (fun e=>z.1 e+s*entriesOf (wMat z.2 1) e+t*entriesOf (wMat z.2 0*wMat z.2 2) e)).det) 0) 0:=by
 constructor
 · rw [actual_double_mark,doubleMarked,doubleMarkedValue,Fintype.sum_prod_type]
   apply sum_congr rfl;intro e _
   apply sum_congr rfl;intro f _
   unfold qWords cofactorPair
   rw [read_qWords]
   ring
 · rw [actual_double_mark,doubleMarked,doubleMarkedValue,Fintype.sum_prod_type]
   apply sum_congr rfl;intro e _
   apply sum_congr rfl;intro f _
   unfold rWords cofactorPair
   rw [read_rWords]
   ring

#print axioms actual_two_open_words
end AdS5CFT4.Protected.GiantCofactor
