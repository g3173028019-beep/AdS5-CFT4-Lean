import AdS5CFT4.SUSY.SU2HolomorphicTraceClifford

/-! The eight ordered products of three actual traceless
2×2 matrices close under left multiplication, over the
six physical Gram entries. The table keeps explicit
degree so it can be used for arbitrary-length trace words
and a rigorous finite-dimensional Hilbert upper bound. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Matrix Finset
open scoped BigOperators Matrix

def gramSix(k:Fin 6):Three:=![gramEntry 0 0,gramEntry 0 1,gramEntry 0 2,
  gramEntry 1 1,gramEntry 1 2,gramEntry 2 2] k

def canonDegree(k:Fin 8):ℕ:=![0,1,1,1,2,2,2,3] k

def canonMat(k:Fin 8):ColorMat:=
  ![1,actualLetter 0,actualLetter 1,actualLetter 2,
    actualLetter 0*actualLetter 1,actualLetter 0*actualLetter 2,
    actualLetter 1*actualLetter 2,actualLetter 0*(actualLetter 1*actualLetter 2)] k

structure Step where
  coefficient:ℂ
  gram:Option (Fin 6)
  output:Fin 8

def plain(k:Fin 8):Step:=⟨1,none,k⟩
def negative(k:Fin 8):Step:=⟨-1,none,k⟩
def pair(k:Fin 6)(b:Fin 8):Step:=⟨1,some k,b⟩
def twice(k:Fin 6)(b:Fin 8):Step:=⟨2,some k,b⟩
def negativePair(k:Fin 6)(b:Fin 8):Step:=⟨-1,some k,b⟩
def negativeTwice(k:Fin 6)(b:Fin 8):Step:=⟨-2,some k,b⟩

def table(i:Fin 3)(k:Fin 8):List Step:=
  (![![ [plain 1],[pair 0 0],[plain 4],[plain 5],
        [pair 0 2],[pair 0 3],[plain 7],[pair 0 6]],
     ![ [plain 2],[twice 1 0,negative 4],[pair 3 0],[plain 6],
        [twice 1 2,negativePair 3 1],[twice 1 3,negative 7],
        [pair 3 3],[twice 1 6,negativePair 3 5]],
     ![ [plain 3],[twice 2 0,negative 5],[twice 4 0,negative 6],[pair 5 0],
        [twice 2 2,negativeTwice 4 1,plain 7],[twice 2 3,negativePair 5 1],
        [twice 4 3,negativePair 5 2],[twice 2 6,negativeTwice 4 5,pair 5 4]]] i) k

def gramOpt(g:Option (Fin 6)):Three:=g.elim 1 gramSix

def evalStep(s:Step):ColorMat:=(C s.coefficient*gramOpt s.gram) • canonMat s.output

lemma square_left(i:Fin 3)(M:ColorMat):
    actualLetter i*(actualLetter i*M)=gramEntry i i • M:=by
  rw [←mul_assoc,actual_square,Matrix.smul_mul,one_mul]

lemma swap_left(i j:Fin 3)(M:ColorMat):
    actualLetter j*(actualLetter i*M)=
      (2*gramEntry i j) • M-actualLetter i*(actualLetter j*M):=by
  rw [←mul_assoc,actual_swap,sub_mul,Matrix.smul_mul,one_mul,mul_assoc]

lemma table_degree(i:Fin 3)(k:Fin 8)(s:Step)(H:s∈table i k):
    canonDegree s.output+(if s.gram.isSome then 2 else 0)=canonDegree k+1:=by
  fin_cases i <;>fin_cases k <;>
    simp [table,plain,negative,pair,twice,negativePair,negativeTwice] at H
  all_goals
    first
    | (subst s; decide)
    | (rcases H with rfl | rfl; all_goals decide)
    | (rcases H with rfl | rfl | rfl; all_goals decide)


theorem actual_left_table(i:Fin 3)(k:Fin 8):
    actualLetter i*canonMat k=((table i k).map evalStep).sum:=by
  fin_cases i <;>fin_cases k <;>
    simp [table,plain,negative,pair,twice,negativePair,negativeTwice,evalStep,
      canonMat,gramSix,gramOpt,actual_square,square_left,actual_swap 0 1,
      actual_swap 0 2,actual_swap 1 2,swap_left 0 1,swap_left 0 2,swap_left 1 2,
      Matrix.mul_smul,Matrix.smul_mul,mul_sub,mul_add,sub_mul,add_mul,sub_eq_add_neg,
      ←neg_smul,map_ofNat,neg_one_smul] <;> try abel

#print axioms table_degree
#print axioms actual_left_table
end AdS5CFT4.SUSY.SU2Holomorphic
