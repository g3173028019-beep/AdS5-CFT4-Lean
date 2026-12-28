import AdS5CFT4.Protected.IIBFirstMassiveSpinNineTrace

/-! Actual symmetric traceless tensors for the massive Spin(9)
44 and their decomposition into transverse Spin(8) 35+8+1.
The original transverse rank-two tensor is independently split
into its symmetric traceless, antisymmetric, and scalar pieces.
The entries themselves, including the ninth row and column, are
reconstructed with exact trace conditions. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix Finset
open scoped Classical
abbrev Tensor8:=Matrix I8 I8 ℂ
abbrev Tensor9:=Matrix I9 I9 ℂ

def symPart8(A:Tensor8):Tensor8:=(1/2:ℂ) • (A+Aᵀ)
def antisymPart8(A:Tensor8):Tensor8:=(1/2:ℂ) • (A-Aᵀ)
def tracePart8(A:Tensor8):Tensor8:=(A.trace/8) • 1
def tracelessPart8(A:Tensor8):Tensor8:=symPart8 A-tracePart8 A

theorem tensor8_split(A:Tensor8):
 A=tracelessPart8 A+antisymPart8 A+tracePart8 A ∧
 (tracelessPart8 A)ᵀ=tracelessPart8 A ∧
 (antisymPart8 A)ᵀ= -antisymPart8 A ∧ (tracelessPart8 A).trace=0:=by
 have D:Fintype.card I8=8:=by decide
 refine ⟨?_,?_,?_,?_⟩
 · unfold tracelessPart8 antisymPart8 symPart8
   ext i j
   simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul]
   ring
 · simp [tracelessPart8,symPart8,tracePart8,transpose_add,add_comm]
 · unfold antisymPart8
   rw [transpose_smul,transpose_sub,transpose_transpose,←smul_neg,neg_sub]
 · simp [tracelessPart8,symPart8,tracePart8,trace_sub,trace_smul,trace_add,trace_transpose,trace_one,D]
   ring

def insertNinth(A:Tensor8)(v:I8→ℂ)(s:ℂ):Tensor9:=
 fun i j=>match i,j with
 | .some i,.some j=>A i j+(s/8)*(1:Tensor8) i j
 | .none,.some j=>v j
 | .some i,.none=>v i
 | .none,.none=>-s

theorem sym9_read(A:Tensor8)(v:I8→ℂ)(s:ℂ)(H:Aᵀ=A)(Z:A.trace=0):
 (insertNinth A v s)ᵀ=insertNinth A v s ∧ (insertNinth A v s).trace=0:=by
 constructor
 · ext i j
   cases i <;>cases j <;>simp [insertNinth]
   rename_i i j
   have E:=congrArg (fun M:Tensor8=>M i j) H
   have F:A j i=A i j:=E
   rw [F]
   congr 1
   by_cases h:i=j
   · subst j;simp
   · simp [Matrix.one_apply,h,Ne.symm h]
 · change (∑i:I9,insertNinth A v s i i)=0
   rw [Fintype.sum_option]
   simp only [insertNinth,Matrix.one_apply_eq,mul_one,sum_add_distrib,sum_const,card_univ]
   change -s+(A.trace+_) =0
   rw [Z,show Fintype.card I8=8 by decide]
   push_cast;ring

def transverse(A:Tensor9):Tensor8:=A.submatrix some some
def ninthVector(A:Tensor9):I8→ℂ:=fun i=>A none (some i)
def ninthScalar(A:Tensor9):ℂ:= -(A none none)

lemma transverse_trace(A:Tensor9)(Z:A.trace=0):(transverse A).trace=ninthScalar A:=by
 change (∑i:I9,A i i)=0 at Z
 rw [Fintype.sum_option] at Z
 unfold transverse ninthScalar
 change (∑i:I8,A (some i) (some i))= -A none none
 exact eq_neg_of_add_eq_zero_right Z

def transverseTraceless(A:Tensor9):Tensor8:=transverse A-((ninthScalar A)/8) • 1

theorem extract_actual_sym9(A:Tensor9)(H:Aᵀ=A)(Z:A.trace=0):
 (transverseTraceless A)ᵀ=transverseTraceless A ∧ (transverseTraceless A).trace=0 ∧
 A=insertNinth (transverseTraceless A) (ninthVector A) (ninthScalar A):=by
 have S:(transverse A)ᵀ=transverse A:=by
  ext i j
  exact congrArg (fun B:Tensor9=>B (some i) (some j)) H
 refine ⟨?_,?_,?_⟩
 · simp [transverseTraceless,transpose_sub,S]
 · simp [transverseTraceless,trace_sub,trace_smul,trace_one,transverse_trace A Z,show Fintype.card I8=8 by decide]
 · ext i j
   cases i <;>cases j <;>simp [insertNinth,transverseTraceless,transverse,ninthVector,ninthScalar]
   rename_i i
   exact congrArg (fun B:Tensor9=>B none (some i)) H

/-- Literal SO(9) three-form slots: the ninth-direction component
is an independent transverse antisymmetric two-form, whereas the
all-transverse components give three-forms. -/
abbrev Form3(ι:Type):Type:=ι→ι→ι→ℂ
def wedgeNinth(P:Form3 I8)(B:Tensor8):Form3 I9:=
 fun i j k=>match i,j,k with
 | .some i,.some j,.some k=>P i j k
 | .none,.some j,.some k=>B j k
 | .some i,.none,.some k=> -B i k
 | .some i,.some j,.none=>B i j
 | _,_,_=>0

def alternating3{ι:Type}(P:Form3 ι):Prop:=
 (∀i j k,P j i k= -P i j k) ∧ (∀i j k,P i k j= -P i j k)

theorem wedgeNinth_alt(P:Form3 I8)(B:Tensor8)(HP:alternating3 P)(HB:Bᵀ= -B):
 alternating3 (wedgeNinth P B):=by
 have E(i j:I8):B j i= -B i j:=congrArg (fun C:Tensor8=>C i j) HB
 constructor <;>intro i j k <;>cases i <;>cases j <;>cases k <;>
 simp only [wedgeNinth,neg_zero,neg_neg]
 all_goals
  first
  | rfl
  | exact HP.1 _ _ _
  | exact HP.2 _ _ _
  | exact E _ _

def allTransverse(P:Form3 I9):Form3 I8:=fun i j k=>P (some i) (some j) (some k)
def oneNinth(P:Form3 I9):Tensor8:=fun i j=>P none (some i) (some j)

lemma repeated_zero(P:Form3 I9)(H:alternating3 P)(i j:I9):
 P i i j=0 ∧ P i j i=0 ∧ P j i i=0:=by
 have A:=H.1 i i j
 have B:=H.2 j i i
 have C:=H.1 i j i
 constructor
 · linear_combination A/2
 · constructor
   · linear_combination C-B/2
   · linear_combination B/2

theorem true_form3_split(P:Form3 I9)(H:alternating3 P):
 alternating3 (allTransverse P) ∧ (oneNinth P)ᵀ= -oneNinth P ∧
 P=wedgeNinth (allTransverse P) (oneNinth P):=by
 refine ⟨⟨fun i j k=>H.1 _ _ _,fun i j k=>H.2 _ _ _⟩,?_,?_⟩
 · ext i j
   exact H.2 none (some i) (some j)
 · funext i j k
   cases i <;>cases j <;>cases k <;>simp only [wedgeNinth,allTransverse,oneNinth]
   all_goals
    first
    | rfl
    | exact (repeated_zero P H _ _).1
    | exact (repeated_zero P H _ _).2.1
    | exact (repeated_zero P H _ _).2.2
    | exact H.1 _ _ _
    | rw [H.2,H.1,neg_neg]

#print axioms tensor8_split
#print axioms extract_actual_sym9
#print axioms wedgeNinth_alt
#print axioms true_form3_split
end AdS5CFT4.Protected.IIBMassive
