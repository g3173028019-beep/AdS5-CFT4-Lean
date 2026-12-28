import AdS5CFT4.Perturbative.SO6RibbonSew
import Mathlib.Algebra.MvPolynomial.Derivation
/-! # The actual color Gauss derivation and its normally ordered square
For six adjoints, acting on the entire polynomial coordinate ring. Trace
invariance is derived at finite rank, including arbitrary multitraces.
The complete color-generator square kills such singlets whereas the
normal-ordered second-order term need not; the explicit first-order
contraction is kept as in BKS (2.17)–(2.18). -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6.Gauss
open Matrix MvPolynomial
open scoped BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
abbrev Idx (ι:Type*):=Fin 6×ι×ι
abbrev Q (ι:Type*):=MvPolynomial (Idx ι) ℂ
def field (s:Fin 6):Mat ι (Q ι):=fun i j=>X (s,i,j)
def lift (A:Mat ι ℂ):Mat ι (Q ι):=fun i j=>C (A i j)
def bracket (A B:Mat ι (Q ι)):=A*B-B*A
def dir (A:Mat ι ℂ) (n:Idx ι):=(bracket (lift A) (field n.1)) n.2.1 n.2.2
def G (A:Mat ι ℂ):Derivation ℂ (Q ι) (Q ι):=∑i:Idx ι,dir A i • pderiv i
theorem action (A:Mat ι ℂ) (p:Q ι):G A p=∑i:Idx ι,dir A i*pderiv i p:=by unfold G;simp
theorem on_entry (A:Mat ι ℂ) (i:Idx ι):G A (X i)=dir A i:=by
  rw [action];rw [Finset.sum_eq_single i (by intro j _ h;rw [pderiv_X_of_ne (Ne.symm h),mul_zero]) (by simp)]
  simp
def dMat (A:Mat ι ℂ) (B:Mat ι (Q ι)):Mat ι (Q ι):=fun i j=>G A (B i j)
theorem dField (A:Mat ι ℂ) (s:Fin 6):dMat A (field s)=bracket (lift A) (field s):=by apply Matrix.ext;intro i j;exact on_entry A (s,i,j)
theorem dOne (A:Mat ι ℂ):dMat A 1=0:=by
  apply Matrix.ext;intro i j;by_cases h:i=j <;>simp [dMat,Matrix.one_apply,h,Derivation.map_one_eq_zero]
theorem dLift (A B:Mat ι ℂ):dMat A (lift B)=0:=by
  apply Matrix.ext;intro i j;change G A (C (B i j))=0;exact (G A).map_algebraMap _
theorem dMul (A:Mat ι ℂ) (B C:Mat ι (Q ι)):dMat A (B*C)=dMat A B*C+B*dMat A C:=by
  apply Matrix.ext;intro i j;simp only [dMat,Matrix.mul_apply,map_sum,Derivation.leibniz,smul_eq_mul,Matrix.add_apply,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _=>by ring)
theorem dSub (A:Mat ι ℂ) (B C:Mat ι (Q ι)):dMat A (B-C)=dMat A B-dMat A C:=by apply Matrix.ext;intro i j;simp [dMat]
theorem dTrace (A:Mat ι ℂ) (B:Mat ι (Q ι)):G A B.trace=(dMat A B).trace:=by simp [Matrix.trace,dMat]
def word (w:List (Fin 6)):Mat ι (Q ι):=(w.map field).prod
def tr (w:List (Fin 6)):Q ι:=(word w).trace
theorem conj_word (A:Mat ι ℂ) (w:List (Fin 6)):dMat A (word w)=bracket (lift A) (word w):=by
  induction w with
  | nil =>simp [word,dOne,bracket]
  | cons s w ih =>
    change dMat A (field s*word w)=bracket (lift A) (field s*word w)
    rw [dMul,dField,ih];simp only [bracket,sub_mul,mul_sub,Matrix.mul_assoc];abel
theorem trace_ward (A:Mat ι ℂ) (w:List (Fin 6)):G A (tr w)=0:=by
  rw [tr,dTrace,conj_word,bracket,Matrix.trace_sub,Matrix.trace_mul_comm];abel
def multi (W:List (List (Fin 6))):Q ι:=(W.map tr).prod
theorem multi_ward (A:Mat ι ℂ) (W:List (List (Fin 6))):G A (multi W)=0:=by
  induction W with
  | nil =>simp [multi,Derivation.map_one_eq_zero]
  | cons w W ih=>change G A (tr w*multi W)=0;rw [Derivation.leibniz,trace_ward,ih];simp
theorem dir_derivative (A B:Mat ι ℂ) (i:Idx ι):
    G A (dir B i)=(bracket (lift B) (bracket (lift A) (field i.1))) i.2.1 i.2.2:=by
  change dMat A (bracket (lift B) (field i.1)) i.2.1 i.2.2=_
  rw [bracket,dSub,dMul,dMul,dLift,dField,zero_mul,mul_zero,zero_add,add_zero];rfl
def normal (A B:Mat ι ℂ) (p:Q ι):=∑i:Idx ι,∑j:Idx ι,dir B i*dir A j*pderiv j (pderiv i p)
def contact (A B:Mat ι ℂ) (p:Q ι):=∑i:Idx ι,
  (bracket (lift B) (bracket (lift A) (field i.1))) i.2.1 i.2.2 *pderiv i p
theorem normal_order (A B:Mat ι ℂ) (p:Q ι):G A (G B p)=normal A B p+contact A B p:=by
  rw [action B p,map_sum];unfold normal contact;rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;rw [Derivation.leibniz,dir_derivative,action]
  simp only [smul_eq_mul,Finset.mul_sum,mul_assoc];ring
theorem singlet_contact (A B:Mat ι ℂ) (W:List (List (Fin 6))):
    normal A B (multi W)= -contact A B (multi W):=by
  have H:=normal_order A B (multi W);rw [multi_ward,map_zero] at H;linear_combination -H
end AdS5CFT4.Perturbative.SO6.Gauss
#print axioms AdS5CFT4.Perturbative.SO6.Gauss.singlet_contact
