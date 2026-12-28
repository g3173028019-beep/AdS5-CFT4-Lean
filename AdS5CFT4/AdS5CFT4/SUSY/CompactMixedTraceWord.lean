import AdS5CFT4.SUSY.CompactSU2TraceProduct

/-! All actual matrix words reduce to eight ordered
Z^a Ψ^b matrices over radial/even and odd trace
prefixes. Inductive closure is unbounded in length;
there is no finite word enumeration. -/
namespace AdS5CFT4.SUSY.CompactTrace
open Matrix BigOperators
variable {A:Type*}[Ring A](S:Six A)

def zM:=bosonMat S
def fM:=fermionMat S
def qM:=diagOp (qOp S)
def uM:=diagOp (uOp S)

lemma z_q:zM S*qM S=qM S*zM S:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [zM,qM,bosonMat,diagOp,Matrix.diagonal_mul,Matrix.mul_diagonal,q_bb S]

lemma f_q:fM S*qM S=qM S*fM S:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [fM,qM,fermionMat,diagOp,Matrix.diagonal_mul,Matrix.mul_diagonal,q_ff S]

lemma z_u:zM S*uM S=uM S*zM S:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [zM,uM,bosonMat,diagOp,Matrix.diagonal_mul,Matrix.mul_diagonal,u_bb S]

lemma f_u:fM S*uM S= -(uM S*fM S):=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [fM,uM,fermionMat,diagOp,Matrix.diagonal_mul,Matrix.mul_diagonal,u_ff S]

lemma z_two:zM S*zM S=qM S:=actual_boson_square S
lemma f_z:fM S*zM S=uM S-zM S*fM S:=by
  have H:=actual_mixed_anticommutator S
  change zM S*fM S+fM S*zM S=uM S at H
  rw [←H]
  abel

def fPower(j:Fin 4):Matrix2 A:=![1,fM S,fM S*fM S,fM S*(fM S*fM S)] j

def orderedMat(a:Bool)(j:Fin 4):Matrix2 A:=
  if a then zM S*fPower S j else fPower S j

inductive MatNormal : Matrix2 A→Prop where
  | base (a:Bool)(j:Fin 4):MatNormal (orderedMat S a j)
  | zero:MatNormal 0
  | add {M N}:MatNormal M→MatNormal N→MatNormal (M+N)
  | neg {M}:MatNormal M→MatNormal (-M)
  | radial {M}:MatNormal M→MatNormal (qM S*M)
  | oddPrefix {M}:MatNormal M→MatNormal (uM S*M)

theorem actual_Z_normal {M:Matrix2 A}(H:MatNormal S M):MatNormal S (zM S*M):=by
  induction H with
  | base a j=>
    cases a
    · exact MatNormal.base true j
    · simp only [orderedMat,if_true,←mul_assoc,z_two]
      exact MatNormal.radial (MatNormal.base false j)
  | zero=>simpa using (MatNormal.zero (S:=S))
  | add m n ihm ihn=>rw [mul_add];exact MatNormal.add ihm ihn
  | neg m ihm=>rw [mul_neg];exact MatNormal.neg ihm
  | radial m ih=>rw [←mul_assoc,z_q,mul_assoc];exact MatNormal.radial ih
  | oddPrefix m ih=>rw [←mul_assoc,z_u,mul_assoc];exact MatNormal.oddPrefix ih

lemma actual_fPower_normal(j:Fin 4):MatNormal S (fM S*fPower S j):=by
  fin_cases j
  · simpa [fPower,orderedMat] using (MatNormal.base (S:=S) false 1)
  · exact MatNormal.base false 2
  · exact MatNormal.base false 3
  · change MatNormal S (fermionMat S*(fermionMat S*(fermionMat S*fermionMat S)))
    rw [actual_fermion_four]
    exact MatNormal.zero

theorem actual_Psi_normal {M:Matrix2 A}(H:MatNormal S M):MatNormal S (fM S*M):=by
  induction H with
  | base a j=>
    cases a
    · exact actual_fPower_normal S j
    · change MatNormal S (fM S*(zM S*fPower S j))
      rw [←mul_assoc,f_z,sub_mul,mul_assoc,sub_eq_add_neg]
      exact MatNormal.add (MatNormal.oddPrefix (MatNormal.base false j))
        (MatNormal.neg (actual_Z_normal S (actual_fPower_normal S j)))
  | zero=>simpa using (MatNormal.zero (S:=S))
  | add m n ihm ihn=>rw [mul_add];exact MatNormal.add ihm ihn
  | neg m ihm=>rw [mul_neg];exact MatNormal.neg ihm
  | radial m ih=>rw [←mul_assoc,f_q,mul_assoc];exact MatNormal.radial ih
  | oddPrefix m ih=>rw [←mul_assoc,f_u,neg_mul,mul_assoc];exact MatNormal.neg (MatNormal.oddPrefix ih)

def wordMat:List Bool→Matrix2 A
  | []=>1
  | x::xs=>(if x then fM S else zM S)*wordMat xs

theorem actual_all_words_normal(w:List Bool):MatNormal S (wordMat S w):=by
  induction w with
  | nil=>exact MatNormal.base false 0
  | cons b w ih=>
    cases b
    · exact actual_Z_normal S ih
    · exact actual_Psi_normal S ih

#print axioms actual_Z_normal
#print axioms actual_Psi_normal
#print axioms actual_all_words_normal
end AdS5CFT4.SUSY.CompactTrace
