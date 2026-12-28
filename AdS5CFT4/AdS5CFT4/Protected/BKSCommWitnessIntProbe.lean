import AdS5CFT4.Protected.BKSRawWordDivergence
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
def ncIntX:Mat 3 ℤ:=!![1,0,0;0,-1,0;0,0,0]
def ncIntY:Mat 3 ℤ:=!![0,1,0;1,0,0;0,0,0]
def ncIntLetter(a:Fin 2):Mat 3 ℤ:=if a=0 then ncIntX else ncIntY
def ncTestCoord:Coord 2 3→ℂ:=fun e=>(ncIntLetter e.1 e.2.1 e.2.2:ℤ)
def ncEvalHom:Poly 2 3→+*ℂ:=eval ncTestCoord
def ncMatMap:Mat 3 (Poly 2 3)→+*Mat 3 ℂ:=ncEvalHom.mapMatrix
def ncIntMap:Mat 3 ℤ→+*Mat 3 ℂ:=(Int.castRingHom ℂ).mapMatrix
lemma ncMat_letter(a:Fin 2):ncMatMap (Z a)=ncIntMap (ncIntLetter a):=by
 apply Matrix.ext;intro i j
 change eval ncTestCoord (X (a,i,j))=_;rw [eval_X];rfl
lemma ncMat_trace(A:Mat 3 (Poly 2 3)):ncEvalHom (trace A)=trace (ncMatMap A):=AddMonoidHom.map_trace ncEvalHom A
lemma ncInt_trace(A:Mat 3 ℤ):((trace A:ℤ):ℂ)=trace (ncIntMap A):=AddMonoidHom.map_trace (Int.castRingHom ℂ) A
lemma ncMat_smul(c:Poly 2 3)(A:Mat 3 (Poly 2 3)):ncMatMap (c•A)=ncEvalHom c • ncMatMap A:=by
 apply Matrix.ext;intro i j
 change ncEvalHom (c*A i j)=ncEvalHom c*ncEvalHom (A i j);exact map_mul _ _ _
lemma ncInt_smul(c:ℤ)(A:Mat 3 ℤ):ncIntMap (c•A)=(c:ℂ)•ncIntMap A:=by
 apply Matrix.ext;intro i j
 change (Int.castRingHom ℂ) (c*A i j)=(c:ℂ)*(Int.castRingHom ℂ) (A i j);exact map_mul _ _ _
def ncIntWord(w:List (Fin 2)):Mat 3 ℤ:=(w.map ncIntLetter).prod
lemma ncMat_word(w:List (Fin 2)):ncMatMap (ncWord 3 w)=ncIntMap (ncIntWord w):=by
 induction w with
  |nil=>simp [ncWord_nil,ncIntWord]
  |cons b w ih=>rw [ncWord_cons,map_mul,ncMat_letter,ih];change _=ncIntMap (ncIntLetter b*ncIntWord w);rw [map_mul]
def ncIntLeft(a:Fin 2)(P:Mat 3 ℤ):List (Fin 2)→Mat 3 ℤ
 | []=>0
 | b::w => (if a=b then trace P•ncIntWord w else 0)+ncIntLeft a (P*ncIntLetter b) w
def ncIntRight(a:Fin 2)(P:Mat 3 ℤ):List (Fin 2)→Mat 3 ℤ
 | []=>0
 | b::w => (if a=b then trace (ncIntWord w)•P else 0)+ncIntRight a (P*ncIntLetter b) w
lemma ncMat_leftRead(a:Fin 2)(P:Mat 3 (Poly 2 3))(Q:Mat 3 ℤ)(w:List (Fin 2))(E:ncMatMap P=ncIntMap Q):ncMatMap (ncLeftRead 3 a P w)=ncIntMap (ncIntLeft a Q w):=by
 induction w generalizing P Q with
  |nil=>simp [ncLeftRead,ncIntLeft]
  |cons b w ih=>
    rw [ncLeftRead,ncIntLeft,map_add,map_add,ih _ _ (by rw [map_mul,map_mul,E,ncMat_letter])]
    by_cases h:a=b
    · simp only [if_pos h,ncMat_smul,ncInt_smul,ncMat_word,ncMat_trace,E,ncInt_trace]
    · simp [h]
lemma ncMat_rightRead(a:Fin 2)(P:Mat 3 (Poly 2 3))(Q:Mat 3 ℤ)(w:List (Fin 2))(E:ncMatMap P=ncIntMap Q):ncMatMap (ncRightRead 3 a P w)=ncIntMap (ncIntRight a Q w):=by
 induction w generalizing P Q with
  |nil=>simp [ncRightRead,ncIntRight]
  |cons b w ih=>
    rw [ncRightRead,ncIntRight,map_add,map_add,ih _ _ (by rw [map_mul,map_mul,E,ncMat_letter])]
    by_cases h:a=b
    · simp only [if_pos h,ncMat_smul,ncInt_smul,ncMat_word,ncMat_trace,E,ncInt_trace]
    · simp [h]
theorem actual_ncInt_left(a:Fin 2)(w:List (Fin 2)):ncMatMap (ncLeft a (ncWord 3 w))=ncIntMap (ncIntLeft a 1 w):=by rw [actual_ncLeft_word,ncMat_leftRead a 1 1 w (by simp)]
theorem actual_ncInt_right(a:Fin 2)(w:List (Fin 2)):ncMatMap (ncRight a (ncWord 3 w))=ncIntMap (ncIntRight a 1 w):=by rw [actual_ncRight_word,ncMat_rightRead a 1 1 w (by simp)]
#print axioms actual_ncInt_left
#print axioms actual_ncInt_right
end AdS5CFT4.Protected.TwoLoopBPS
