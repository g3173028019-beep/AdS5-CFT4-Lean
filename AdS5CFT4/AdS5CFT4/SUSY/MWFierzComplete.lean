import AdS5CFT4.SUSY.MWFierzTables
import AdS5CFT4.SUSY.MWFierzSparseCert

/-! Finite coefficient completeness in each genuine 4-spinor
factor. Only 4^4 small Gaussian-integer coefficients per
factor are decided, in four bounded slices. The table entries
are previously proved identical to actual physical Clifford
entries. No external numeric evaluation or custom axiom is
used in the kernel certificate. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWFierz
open IIBSpin SchurKK

lemma ev_add(x y:ZC):ev (x+y)=ev x+ev y:=by
 rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
 unfold ev
 simp [Prod.fst_add,Prod.snd_add,Int.cast_add]
 ring
lemma ev_zero:ev 0=0:=by simp [ev]
def evHom:ZC→+ℂ where
 toFun:=ev
 map_zero':=ev_zero
 map_add':=ev_add
lemma ev_neg(x:ZC):ev (-x)= -ev x:=evHom.map_neg x
lemma ev_sub(x y:ZC):ev (x-y)=ev x-ev y:=evHom.map_sub x y
lemma ev_sum {ι:Type*}[Fintype ι](f:ι→ZC):ev (∑i:ι,f i)=∑i:ι,ev (f i):=map_sum evHom f _
lemma ev_mul(x y:ZC):ev (zmul x y)=ev x*ev y:=by
 unfold zmul ev
 push_cast
 ring_nf
 simp [Complex.I_sq]
 ring
lemma JA_skew(a b:Spin):JA a b= -JA b a:=by
 rw [JA_read,JA_read,certJA,ev_neg]
lemma JS_skew(a b:Spin):JS a b= -JS b a:=by
 rw [JS_read,JS_read,certJS,ev_neg]
def antisymGram(J:M)(a b c d:Spin):ℂ:=2*(J a c*J b d-J a d*J b c)-J a b*J c d
lemma completeA(a b c d:Spin):
 ∑i:Fin 5,sig10 (.inl i)*(JA*ga i) a b*(JA*ga i) c d=antisymGram JA a b c d:=by
 calc
  _=ev (sumA (code a) (code b) (code c) (code d)):=by
   unfold sumA
   rw [ev_sum]
   apply Finset.sum_congr rfl
   intro i hi
   by_cases E:i=0 <;> simp [sig10,E,A_read,ev_mul,ev_neg]
  _=ev (rhs tabJA (code a) (code b) (code c) (code d)):=congrArg ev (certA _ _ _ _)
  _=_:=by
   unfold rhs antisymGram
   simp only [ev_sub,ev_add,ev_mul,JA_read]
   ring
lemma completeS(a b c d:Spin):
 ∑i:Fin 5,(JS*τ i) a b*(JS*τ i) c d=antisymGram JS a b c d:=by
 calc
  _=ev (sumS (code a) (code b) (code c) (code d)):=by
   unfold sumS
   rw [ev_sum]
   simp_rw [ev_mul,S_read]
  _=ev (rhs tabJS (code a) (code b) (code c) (code d)):=congrArg ev (certS _ _ _ _)
  _=_:=by
   unfold rhs antisymGram
   simp only [ev_sub,ev_add,ev_mul,JS_read]
   ring
#print axioms certA
#print axioms certS
#print axioms completeA
#print axioms completeS
end AdS5CFT4.SUSY.MWFierz
