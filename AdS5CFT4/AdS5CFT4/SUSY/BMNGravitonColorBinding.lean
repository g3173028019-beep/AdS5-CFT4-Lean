import AdS5CFT4.SUSY.BMNGravitonObstruction
/-! Literal finite-SU(2) scalar, gaugino and f letter operators and
bilinear fundamental color traces belong to the excluded quadratic
algebra. This binds the physical S₂ representatives without assuming
a coordinate lift from Cartan eigenvalues. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology

inductive ActualTag
 | scalar (m:I)
 | odd (m:I)
 | field

def actualTag : ActualTag→I→A
 | .scalar m,c=>scalarLetter m c
 | .odd m,c=>oddLetter m c
 | .field,c=>fieldLetter c

def tagExp : ActualTag→I→Exp
 | .field,c=>Finsupp.single c 1
 | _,_=>0
def tagBos : ActualTag→I→List Slot
 | .scalar m,c=>[idx (m,c)]
 | _,_=>[]
def tagOdd : ActualTag→I→List Slot
 | .odd m,c=>[idx (m,c)]
 | _,_=>[]

lemma actualTag_mark (t:ActualTag)(c:I):
    actualTag t c=markedWord (tagExp t c) (tagBos t c) (tagOdd t c):=by
  cases t <;>
    simp [actualTag,markedWord,tagExp,tagBos,tagOdd,phiWord,psiWord,phi_idx,
      psiSlot,lab_idx,scalarLetter,oddLetter,fieldLetter,Algebra.algebraMap_eq_smul_one]

lemma tag_degree (t:ActualTag)(c:I):
    (∑j:I,tagExp t c j)+(tagBos t c).length+(tagOdd t c).length=1:=by
  cases t <;>simp [tagExp,tagBos,tagOdd,Finsupp.single_apply]

theorem actual_tag_pair (t u:ActualTag)(c d:I):
    QuadraticProduct (prod (actualTag t c) (actualTag u d)):=by
  rw [actualTag_mark,actualTag_mark,markedWord_mul]
  apply QuadraticProduct.letter
  simp only [Finsupp.add_apply,Finset.sum_add_distrib,List.length_append]
  have H:=tag_degree t c
  have K:=tag_degree u d
  omega

lemma quadratic_sum {J:Type*} (s:Finset J)(g:J→A)
    (h:∀j∈s,QuadraticProduct (g j)): QuadraticProduct (∑j∈s,g j):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp; exact .zero
  | insert j s hj ih=>
    rw [Finset.sum_insert hj]
    exact .add (h j (Finset.mem_insert_self _ _))
      (ih (fun a ha=>h a (Finset.mem_insert_of_mem ha)))

lemma prod_sum_left {J:Type*}(s:Finset J)(g:J→A)(b:A):
    prod (∑j∈s,g j) b=∑j∈s,prod (g j) b:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [prod_zero_left]
  | insert j s hj ih=>simp [Finset.sum_insert hj,prod_add_left,ih]

lemma prod_sum_right {J:Type*}(s:Finset J)(g:J→A)(a:A):
    prod a (∑j∈s,g j)=∑j∈s,prod a (g j):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [prod_zero_right]
  | insert j s hj ih=>simp [Finset.sum_insert hj,prod_add_right,ih]

/-- Actual finite-color matrix entries from the normalized su2 basis. -/
def tagEntry(t:ActualTag)(i j:Fin 2):A:=
  ∑c:I,(MvPolynomial.C (color c i j):R) • actualTag t c

def tagTrace(t u:ActualTag):A:=
  ∑i:Fin 2,∑j:Fin 2,prod (tagEntry t i j) (tagEntry u j i)

theorem actual_color_trace_quadratic(t u:ActualTag):
    QuadraticProduct (tagTrace t u):=by
  unfold tagTrace tagEntry
  simp only [prod_sum_left,prod_sum_right]
  apply quadratic_sum
  intro i hi
  apply quadratic_sum
  intro j hj
  apply quadratic_sum
  intro c hc
  apply quadratic_sum
  intro d hd
  rw [prod_smul_left,prod_smul_right]
  exact .smul _ (.smul _ (actual_tag_pair t u d c))

#print axioms actual_tag_pair
#print axioms actual_color_trace_quadratic
end AdS5CFT4.SUSY.BMNCohomology
