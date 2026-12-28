import AdS5CFT4.SUSY.SurfaceSuperClosure
import Mathlib.Tactic.LinearCombination
/-! Read the two actual weight blocks: in each, the twistor
Hermitian form has signature (1,1), the flavor metric is compact,
and the two block traces agree independently. Thus the block
carrier has the real su(1,1|2) conditions sector by sector;
the ambient common central quotient is treated separately. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.Surface

def tidx(s k:Fin 2):T4:=if k=0 then Sum.inl s else Sum.inr s
def fidx(s k:Fin 2):F4:=⟨2*s.val+k.val,by omega⟩
def twBlock(A:TMat)(s:Fin 2):Bispinor:=A.submatrix (tidx s) (tidx s)
def flBlock(D:FMat)(s:Fin 2):Bispinor:=D.submatrix (fidx s) (fidx s)
def h2Null:Bispinor:=!![0,1;1,0]

lemma tw_trace(A:TMat):A.trace=(twBlock A 0).trace+(twBlock A 1).trace:=by
 simp [Matrix.trace,twBlock,tidx,Fintype.sum_sum_type,Fin.sum_univ_two]
 ring
lemma fl_trace(D:FMat):D.trace=(flBlock D 0).trace+(flBlock D 1).trace:=by
 simp [Matrix.trace,flBlock,fidx,Fin.sum_univ_succ]
 ring
lemma tw_weight_trace(A:TMat):(JT*A).trace=(twBlock A 0).trace-(twBlock A 1).trace:=by
 simp [Matrix.trace,twBlock,tidx,JT,Matrix.diagonal_mul,tWeight,Fintype.sum_sum_type,Fin.sum_univ_two]
 ring
lemma fl_weight_trace(D:FMat):(JF*D).trace=(flBlock D 0).trace-(flBlock D 1).trace:=by
 simp [Matrix.trace,flBlock,fidx,JF,Matrix.diagonal_mul,fWeight,Fin.sum_univ_succ]
 ring

theorem separate_supertraces(X:SurfaceEven)(s:Fin 2): (twBlock X.1.a s).trace=(flBlock X.1.d s).trace:=by
 have E:=X.1.real'.2.2
 have F:=X.2.2.2
 rw [tw_trace,fl_trace] at E
 rw [tw_weight_trace,fl_weight_trace] at F
 fin_cases s
 · change (twBlock X.1.a 0).trace=(flBlock X.1.d 0).trace
   linear_combination (E+F)/2
 · change (twBlock X.1.a 1).trace=(flBlock X.1.d 1).trace
   linear_combination (E-F)/2

lemma tw_block_real(X:RawEven)(s:Fin 2):
 (twBlock X.a s)ᴴ*h2Null+h2Null*twBlock X.a s=0:=by
 ext i j
 have E:=congrArg (fun M:TMat=>M (tidx s i) (tidx s j)) X.real'.1
 simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.zero_apply]
 fin_cases s <;>fin_cases i <;>fin_cases j <;>
 simpa [tidx,twBlock,h2Null,H,Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_sum_type,
  Fin.sum_univ_two,Matrix.one_apply] using E
lemma fl_block_real(X:RawEven)(s:Fin 2):
 (flBlock X.d s)ᴴ+flBlock X.d s=0:=by
 ext i j
 have E:=congrArg (fun M:FMat=>M (fidx s i) (fidx s j)) X.real'.2.1
 simpa [flBlock,Matrix.conjTranspose_apply] using E

lemma tw_off(X:SurfaceEven)(s r:Fin 2)(i j:Fin 2)(h:s≠r):
 X.1.a (tidx s i) (tidx r j)=0:=by
 have E:=congrArg (fun M:TMat=>M (tidx s i) (tidx r j)) X.2.1
 fin_cases s <;>fin_cases r <;>simp at h <;>
 fin_cases i <;>fin_cases j <;>
 simp [JT,tWeight,tidx,Matrix.diagonal_mul,Matrix.mul_diagonal] at E ⊢ <;>first | linear_combination E/2 | linear_combination -E/2
lemma fl_off(X:SurfaceEven)(s r:Fin 2)(i j:Fin 2)(h:s≠r):
 X.1.d (fidx s i) (fidx r j)=0:=by
 have E:=congrArg (fun M:FMat=>M (fidx s i) (fidx r j)) X.2.2.1
 fin_cases s <;>fin_cases r <;>simp at h <;>
 fin_cases i <;>fin_cases j <;>
 simp [JF,fWeight,fidx,Matrix.diagonal_mul,Matrix.mul_diagonal] at E ⊢ <;>first | linear_combination E/2 | linear_combination -E/2

theorem each_real_block(X:SurfaceEven)(s:Fin 2):
 (twBlock X.1.a s)ᴴ*h2Null+h2Null*twBlock X.1.a s=0 ∧
 (flBlock X.1.d s)ᴴ+flBlock X.1.d s=0 ∧
 (twBlock X.1.a s).trace=(flBlock X.1.d s).trace:=
 ⟨tw_block_real X.1 s,fl_block_real X.1 s,separate_supertraces X s⟩

#print axioms each_real_block
#print axioms tw_off
#print axioms fl_off
end AdS5CFT4.SUSY.Super.Surface
